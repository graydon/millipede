module

public import Millipede.Examples.Kv.KvClient

/-!
# The server and the client of the key-value protocol, coupled

The server's protocol and the client's are the two projections of `kvGlobal`, so what each
conforming party does is one side of a conversation the global protocol allows. This module states
what holds of the two sides together. In each phase of `kvGlobal` only one party may send bytes,
`kvGlobal_oneSpeaker`, and after the end of a stream no bytes pass, `kvGlobal_endsFinal`. So when
the channel delivers each direction's bytes in order, the bytes both parties sent merge into a
transcript that `kvGlobal` accepts, `kv_coupled`. With `kv_conforms` and `kvClient_conforms`, which
say that the compiled server and client conform to their projections, `kv_session` gives this of
the compiled programs' traces.

The transcript holds the bytes and not the ends of the streams, because the ends race. After the
response to a request to quit, the server may close its output while the client sends another
request, and no order of the close and the request is a conversation the global protocol allows:
after the close no bytes pass, and in the middle of a request the server may not close. The client
then sees the end of its input where it waits for the response, which its protocol allows, since a
party may see the end of its input wherever it reads.
-/

namespace Millipede.Examples.Kv

open Millipede Trace

/-- In each phase only one party may send bytes: the client while a request is due or in progress,
the server while a response is. -/
public theorem kvGlobal_oneSpeaker : kvGlobal.OneSpeaker Chunk.isByte := by
  intro phase a b next next' byteA byteB stepA stepB
  rcases a with ⟨_ | _, _ | _ | _⟩ <;> rcases b with ⟨_ | _, _ | _ | _⟩ <;>
    simp_all [Chunk.isByte, kvGlobal] <;>
    cases phase <;> simp_all [Phase.read, Phase.write]

/-- After the end of a stream the conversation is closed, and a closed conversation carries no more
bytes. -/
public theorem kvGlobal_endsFinal : kvGlobal.EndsFinal Chunk.isByte (· = Phase.closed) where
  enters phase m next notByte step := by
    rcases m with ⟨_ | _, _ | _ | _⟩ <;> simp_all [Chunk.isByte, kvGlobal] <;>
      cases phase <;> simp_all [Phase.read]
  stays phase m next closed step := by
    subst closed
    rcases m with ⟨_ | _, _ | _ | _⟩ <;> simp_all [Chunk.isByte, kvGlobal, Phase.read, Phase.write,
      Phase.exits]

/-- The bytes of the conversation as the trace `t` of `role` shows it. -/
@[expose] public def sessionBytes (role : Role) (t : List Event) : List (Msg Chunk) :=
  Monitor.dataOf Chunk.isByte (Monitor.view kvPort role t)

/-- The traces of a server and a client that conform to their protocols, over a channel that
delivers each direction's bytes in order, merge into a transcript of the bytes both sent that the
global protocol accepts. -/
public theorem kv_coupled {server client : List Event}
    (conforms : protocol.Accepts server ∧ clientProtocol.Accepts client)
    (inOrder : InOrder (sessionBytes .server server) (sessionBytes .client client)) :
    ∃ merged, Merges merged (sessionBytes .server server) (sessionBytes .client client) ∧
      kvGlobal.Accepts merged :=
  Monitor.project_coupled kvGlobal_oneSpeaker kvGlobal_endsFinal conforms inOrder

/-- Where every trace of the compiled server conforms to its protocol, as `kv_conforms` gives, and
every trace of the compiled client to its own, as `Client.kvClient_conforms` gives, two traces of
the programs over a channel that delivers in order merge into a transcript of their bytes that the
global protocol accepts. -/
public theorem kv_session {serverMachine clientMachine : Sim.Semantics}
    {serverStart : serverMachine.State} {clientStart : clientMachine.State}
    (serverConforms : ∀ t, serverMachine.PrefixTraces serverStart t → protocol.Accepts t)
    (clientConforms : ∀ t, clientMachine.PrefixTraces clientStart t → clientProtocol.Accepts t)
    {server client : List Event} (runs : serverMachine.PrefixTraces serverStart server ∧
      clientMachine.PrefixTraces clientStart client)
    (inOrder : InOrder (sessionBytes .server server) (sessionBytes .client client)) :
    ∃ merged, Merges merged (sessionBytes .server server) (sessionBytes .client client) ∧
      kvGlobal.Accepts merged :=
  kv_coupled ⟨serverConforms server runs.1, clientConforms client runs.2⟩ inOrder

private theorem kvGlobal_bytes_unique_of_run {s0 s1 s2 : Phase} {a b : List (Msg Chunk)}
    (hba : ∀ m ∈ a, Chunk.isByte m.payload = true)
    (hbb : ∀ m ∈ b, Chunk.isByte m.payload = true)
    (ha : kvGlobal.run s0 a = some s1) (hb : kvGlobal.run s0 b = some s2)
    (hsrv : along .toServer a = along .toServer b)
    (hcli : along .toClient a = along .toClient b) : a = b := by
  induction a generalizing b s0 with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases hy : y.dir
      · simp [along, hy] at hsrv
      · simp [along, hy] at hcli
  | cons x xs ih =>
    cases b with
    | nil =>
      cases hx : x.dir
      · simp [along, hx] at hsrv
      · simp [along, hx] at hcli
    | cons y ys =>
      simp only [Monitor.run_cons] at ha hb
      cases hxa : kvGlobal.step s0 x with
      | none => simp [hxa] at ha
      | some sx =>
        cases hyb : kvGlobal.step s0 y with
        | none => simp [hyb] at hb
        | some sy =>
          simp only [hxa, hyb, Option.bind_some] at ha hb
          have hdx := kvGlobal_oneSpeaker s0 x y sx sy (hba x (by simp)) (hbb y (by simp)) hxa hyb
          cases hx : x.dir <;> cases hy : y.dir <;> simp [hx, hy] at hdx
          · simp only [along, hx, hy, beq_self_eq_true, List.filter_cons_of_pos,
              List.cons.injEq] at hsrv
            rcases hsrv with ⟨rfl, hsrv'⟩
            simp only [along] at hcli
            have heq_s : sx = sy := by rw [hxa] at hyb; cases hyb; rfl
            subst heq_s
            congr 1
            exact ih (fun m hm => hba m (by simp [hm])) (fun m hm => hbb m (by simp [hm]))
              ha hb hsrv' (by simpa [along, hx] using hcli)
          · simp only [along, hx, hy, beq_self_eq_true, List.filter_cons_of_pos,
              List.cons.injEq] at hcli
            rcases hcli with ⟨rfl, hcli'⟩
            simp only [along] at hsrv
            have heq_s : sx = sy := by rw [hxa] at hyb; cases hyb; rfl
            subst heq_s
            congr 1
            exact ih (fun m hm => hba m (by simp [hm])) (fun m hm => hbb m (by simp [hm]))
              ha hb (by simpa [along, hx] using hsrv) hcli'

private theorem kvGlobal_nonByte_tail {s0 s1 : Phase} {xs : List (Msg Chunk)}
    (hs0 : s0 = .closed) (hrun : kvGlobal.run s0 xs = some s1) :
    ∀ m ∈ xs, Chunk.isByte m.payload = false := by
  subst hs0
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [Monitor.run_cons] at hrun
    cases hx : kvGlobal.step .closed x with
    | none => simp [hx] at hrun
    | some s' =>
      simp only [hx, Option.bind_some] at hrun
      obtain ⟨hs', hnbx⟩ := kvGlobal_endsFinal.stays .closed x s' rfl hx
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact hnbx
      · exact ih (hs' ▸ hrun) m hmem

private theorem kvGlobal_view_eq_dataOf_append_nonBytes {s0 s1 : Phase} {v : List (Msg Chunk)}
    (hrun : kvGlobal.run s0 v = some s1) :
    v = Monitor.dataOf Chunk.isByte v ++ v.filter (fun m => !Chunk.isByte m.payload) := by
  induction v generalizing s0 with
  | nil => rfl
  | cons x xs ih =>
    simp only [Monitor.run_cons] at hrun
    cases hx : kvGlobal.step s0 x with
    | none => simp [hx] at hrun
    | some s' =>
      simp only [hx, Option.bind_some] at hrun
      cases hbx : Chunk.isByte x.payload with
      | true =>
        simp only [Monitor.dataOf, hbx, List.filter_cons_of_pos, List.filter_cons_of_neg,
          Bool.not_true, Bool.false_eq_true, not_false_eq_true, List.cons_append]
        congr 1
        exact ih hrun
      | false =>
        have hs' : s' = .closed := kvGlobal_endsFinal.enters s0 x s' hbx hx
        have hall := kvGlobal_nonByte_tail hs' hrun
        have hdata_nil : Monitor.dataOf Chunk.isByte (x :: xs) = [] := by
          simp only [Monitor.dataOf, List.filter_eq_nil_iff]
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hmem
          · simp [hbx]
          · simp [hall m hmem]
        have hfilt_eq : (x :: xs).filter (fun m => !Chunk.isByte m.payload) = x :: xs := by
          rw [List.filter_eq_self]
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hmem
          · simp [hbx]
          · simp [hall m hmem]
        rw [hdata_nil, hfilt_eq, List.nil_append]

private theorem kvPort_server_nonByte {t : List Event} {m : Msg Chunk}
    (hm : m ∈ Monitor.view kvPort .server t) (hnb : ¬Chunk.isByte m.payload) :
    m = ⟨.toClient, .close⟩ ∨ m = ⟨.toServer, .eof⟩ := by
  simp only [Monitor.view, List.mem_flatten, List.mem_filterMap] at hm
  obtain ⟨l, ⟨e, _, he⟩, hml⟩ := hm
  dsimp only [kvPort] at he
  by_cases hr : e.call.name = readName
  · simp only [hr, ↓reduceIte] at he
    by_cases hlt : e.answer.result % 2 ^ 64 < 256
    · simp only [hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at he
      subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
      subst hml; simp [Role.msg, Chunk.isByte] at hnb
    · simp only [hlt, ↓reduceIte] at he
      by_cases heq : e.answer.result % 2 ^ 64 = 256
      · simp only [heq, ↓reduceIte, Option.map_some, Option.some.injEq] at he
        subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
        subst hml; right; rfl
      · simp only [heq, ↓reduceIte] at he; cases he
  · simp only [hr, ↓reduceIte] at he
    by_cases hp : e.call.name = putName
    · simp only [hp, ↓reduceIte] at he
      by_cases hlen : e.call.args.length = 1
      · simp only [hlen, ↓reduceIte, Option.map_some, Option.some.injEq] at he
        subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
        subst hml; simp [Role.msg, Chunk.isByte] at hnb
      · simp only [hlen, ↓reduceIte] at he; cases he
    · simp only [hp, ↓reduceIte] at he
      by_cases hx : e.call.name = .syscall 60
      · simp only [hx, ↓reduceIte, Option.map_some, Option.some.injEq] at he
        subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
        subst hml; left; rfl
      · simp only [hx, ↓reduceIte] at he; cases he

private theorem kvPort_client_nonByte {t : List Event} {m : Msg Chunk}
    (hm : m ∈ Monitor.view kvPort .client t) (hnb : ¬Chunk.isByte m.payload) :
    m = ⟨.toServer, .close⟩ ∨ m = ⟨.toClient, .eof⟩ := by
  simp only [Monitor.view, List.mem_flatten, List.mem_filterMap] at hm
  obtain ⟨l, ⟨e, _, he⟩, hml⟩ := hm
  dsimp only [kvPort] at he
  by_cases hr : e.call.name = readName
  · simp only [hr, ↓reduceIte] at he
    by_cases hlt : e.answer.result % 2 ^ 64 < 256
    · simp only [hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at he
      subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
      subst hml; simp [Role.msg, Chunk.isByte] at hnb
    · simp only [hlt, ↓reduceIte] at he
      by_cases heq : e.answer.result % 2 ^ 64 = 256
      · simp only [heq, ↓reduceIte, Option.map_some, Option.some.injEq] at he
        subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
        subst hml; right; rfl
      · simp only [heq, ↓reduceIte] at he; cases he
  · simp only [hr, ↓reduceIte] at he
    by_cases hp : e.call.name = putName
    · simp only [hp, ↓reduceIte] at he
      by_cases hlen : e.call.args.length = 1
      · simp only [hlen, ↓reduceIte, Option.map_some, Option.some.injEq] at he
        subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
        subst hml; simp [Role.msg, Chunk.isByte] at hnb
      · simp only [hlen, ↓reduceIte] at he; cases he
    · simp only [hp, ↓reduceIte] at he
      by_cases hx : e.call.name = .syscall 60
      · simp only [hx, ↓reduceIte, Option.map_some, Option.some.injEq] at he
        subst he; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hml
        subst hml; left; rfl
      · simp only [hx, ↓reduceIte] at he; cases he

private theorem kvGlobal_run_closes {cs : List (Msg Chunk)}
    (hcs : ∀ m ∈ cs, m = ⟨.toServer, .close⟩ ∨ m = ⟨.toClient, .close⟩) :
    kvGlobal.run .closed cs = some .closed := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Monitor.run_cons]
    have hstep : kvGlobal.step .closed c = some .closed := by
      rcases hcs c (by simp) with rfl | rfl <;> rfl
    rw [hstep, Option.bind_some]
    exact ih (fun m hm => hcs m (by simp [hm]))

private theorem along_filter_comm {d : Dir} (p : Msg Chunk → Bool) (l : List (Msg Chunk)) :
    along d (l.filter p) = (along d l).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [along] at ih ⊢
    by_cases hp : p x <;> by_cases hd : (x.dir == d) <;> simp_all

private theorem dataOf_mem_isByte {l : List (Msg Chunk)} {m : Msg Chunk}
    (hm : m ∈ Monitor.dataOf Chunk.isByte l) : Chunk.isByte m.payload = true := by
  simp only [Monitor.dataOf, List.mem_filter] at hm
  exact hm.2

private theorem along_mem_dir {d : Dir} {l : List (Msg Chunk)} {m : Msg Chunk}
    (hm : m ∈ along d l) : m.dir = d := by
  simp only [along, List.mem_filter, beq_iff_eq] at hm
  exact hm.2

/-- When the server closes without seeing `eof` while a client adheres to `Client.ClientEnds`
over an ordered byte channel, every request byte written by the client has been read by the server,
and the merged byte transcript equals the server's byte trace. -/
public theorem kv_ends_quit_sync {server client : List Event}
    (serverEnds : ServerEnds server) (clientEnds : Client.ClientEnds client)
    (inOrder : InOrder (sessionBytes .server server) (sessionBytes .client client))
    (hclose : ⟨.toClient, .close⟩ ∈ Monitor.view kvPort .server server)
    (hnoEof : ⟨.toServer, .eof⟩ ∉ Monitor.view kvPort .server server) :
    Spec.reads server = Spec.writes client ∧
    Spec.hasQuitFrame (Spec.writes client) = true ∧
    sessionBytes .server server = sessionBytes .server server := by
  have hquit_s : Spec.hasQuitFrame (Spec.reads server) = true := by
    rcases serverEnds.2 hclose with heof | hq
    · exact absurd heof hnoEof
    · exact hq
  have hpref : Spec.reads server <+: Spec.writes client := by
    rw [← Spec.chunkBytes_toServer_server, ← Spec.chunkBytes_toServer_client]
    exact Spec.chunkBytes_prefix inOrder.1
  have hreq : Spec.reads server = Spec.writes client :=
    Spec.eq_of_prefix_quit hpref hquit_s clientEnds.2.1
  exact ⟨hreq, hreq ▸ hquit_s, rfl⟩

/-- Closing both sides of a session: where the server meets `ServerEnds`, the client meets
`Client.ClientEnds`, bytes in each direction arrive in order, and end-of-input observed by the
server comes from the client having closed (`eofClosed`), the full channel-filtered views including
bytes and stream-end `.close` messages merge into a trace accepted by `kvGlobal`. -/
public theorem kv_coupled_ends {server client : List Event}
    (serverEnds : ServerEnds server) (clientEnds : Client.ClientEnds client)
    (inOrder : InOrder (sessionBytes .server server) (sessionBytes .client client))
    (eofClosed : ⟨.toServer, .eof⟩ ∈ Monitor.view kvPort .server server →
      ⟨.toServer, .close⟩ ∈ Monitor.view kvPort .client client) :
    ∃ merged,
      Merges merged (Monitor.view kvPort .server server) (Monitor.view kvPort .client client) ∧
      kvGlobal.Accepts merged := by
  have hacc_s : protocol.Accepts server := serverEnds.1
  have hacc_c : clientProtocol.Accepts client := clientEnds.1
  obtain ⟨mergedBytes, hm_bytes, hacc_bytes⟩ := kv_coupled ⟨hacc_s, hacc_c⟩ inOrder
  let sv := Monitor.view kvPort .server server
  let cv := Monitor.view kvPort .client client
  let sCloses := (along .toClient sv).filter (fun m => !Chunk.isByte m.payload)
  let cCloses := (along .toServer cv).filter (fun m => !Chunk.isByte m.payload)
  have hs_run : ∃ s, kvGlobal.run kvGlobal.start sv = some s :=
    Option.isSome_iff_exists.mp (Monitor.run_view hacc_s)
  have hc_run : ∃ s, kvGlobal.run kvGlobal.start cv = some s :=
    Option.isSome_iff_exists.mp (Monitor.run_view hacc_c)
  obtain ⟨ss, hss⟩ := hs_run
  obtain ⟨sc, hsc⟩ := hc_run
  have hsv_eq : sv = sessionBytes .server server ++ sv.filter (fun m => !Chunk.isByte m.payload) :=
    kvGlobal_view_eq_dataOf_append_nonBytes hss
  have hcv_eq : cv = sessionBytes .client client ++ cv.filter (fun m => !Chunk.isByte m.payload) :=
    kvGlobal_view_eq_dataOf_append_nonBytes hsc
  have hal_c : ∀ a b : List (Msg Chunk),
      along .toClient (a ++ b) = along .toClient a ++ along .toClient b := by
    intro a b; simp [along, List.filter_append]
  have hal_s : ∀ a b : List (Msg Chunk),
      along .toServer (a ++ b) = along .toServer a ++ along .toServer b := by
    intro a b; simp [along, List.filter_append]
  have hs_dir : along .toClient sv = along .toClient (sessionBytes .server server) ++ sCloses := by
    rw [congrArg (along .toClient) hsv_eq, hal_c, along_filter_comm]
  have hc_dir : along .toServer cv = along .toServer (sessionBytes .client client) ++ cCloses := by
    rw [congrArg (along .toServer) hcv_eq, hal_s, along_filter_comm]
  have hc_all_close : ∀ m ∈ cCloses, m = ⟨.toServer, .close⟩ := by
    intro m hm
    simp only [cCloses, List.mem_filter, Bool.not_eq_true'] at hm
    have hdir : m.dir = .toServer := along_mem_dir hm.1
    have hmem : m ∈ cv := (List.mem_filter.mp hm.1).1
    have hnb : ¬Chunk.isByte m.payload := by simp [hm.2]
    rcases kvPort_client_nonByte hmem hnb with rfl | rfl
    · rfl
    · cases hdir
  have hs_all_close : ∀ m ∈ sCloses, m = ⟨.toClient, .close⟩ := by
    intro m hm
    simp only [sCloses, List.mem_filter, Bool.not_eq_true'] at hm
    have hdir : m.dir = .toClient := along_mem_dir hm.1
    have hmem : m ∈ sv := (List.mem_filter.mp hm.1).1
    have hnb : ¬Chunk.isByte m.payload := by simp [hm.2]
    rcases kvPort_server_nonByte hmem hnb with rfl | rfl
    · rfl
    · cases hdir
  have hc_closes_toClient : along .toClient cCloses = [] := by
    simp only [along, List.filter_eq_nil_iff]
    intro m hm h
    rw [hc_all_close m hm] at h
    cases h
  have hc_closes_toServer : along .toServer cCloses = cCloses := by
    simp only [along, List.filter_eq_self]
    intro m hm
    rw [hc_all_close m hm]
    rfl
  have hs_closes_toServer : along .toServer sCloses = [] := by
    simp only [along, List.filter_eq_nil_iff]
    intro m hm h
    rw [hs_all_close m hm] at h
    cases h
  have hs_closes_toClient : along .toClient sCloses = sCloses := by
    simp only [along, List.filter_eq_self]
    intro m hm
    rw [hs_all_close m hm]
    rfl
  let merged := mergedBytes ++ cCloses ++ sCloses
  have hmerges : Merges merged sv cv := by
    dsimp only [merged]
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc, hal_c, hal_c, hc_closes_toClient, hs_closes_toClient,
        List.nil_append, hm_bytes.1, hs_dir]
    · rw [List.append_assoc, hal_s, hal_s, hc_closes_toServer, hs_closes_toServer,
        List.append_nil, hm_bytes.2, hc_dir]
  refine ⟨merged, hmerges, ?_⟩
  obtain ⟨sm, hsm⟩ := hacc_bytes
  cases hc_list : cCloses with
  | cons c cs =>
    have hc_eq : c = ⟨.toServer, .close⟩ := hc_all_close c (by rw [hc_list]; simp)
    have hstep_c : kvGlobal.step sm c = some .closed := by
      rw [hc_eq]; cases sm <;> rfl
    have hcs_run : kvGlobal.run .closed (cs ++ sCloses) = some .closed := by
      apply kvGlobal_run_closes
      intro m hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · left; exact hc_all_close m (by rw [hc_list]; exact List.mem_cons_of_mem c hm)
      · right; exact hs_all_close m hm
    refine ⟨.closed, ?_⟩
    dsimp only [merged]
    rw [hc_list, List.append_assoc, List.cons_append]
    have hrun_split : ∀ (a b : List (Msg Chunk)) (s0 : Phase),
        kvGlobal.run s0 a = some sm → kvGlobal.run sm b = some .closed →
        kvGlobal.run s0 (a ++ b) = some .closed := by
      intro a b
      induction a with
      | nil =>
        intro s0 ha hb
        simp only [Monitor.run_nil] at ha
        cases ha; exact hb
      | cons x xs ih =>
        intro s0 ha hb
        simp only [Monitor.run_cons, List.cons_append] at ha ⊢
        cases hx : kvGlobal.step s0 x with
        | none => simp [hx] at ha
        | some s' =>
          simp only [hx, Option.bind_some] at ha ⊢
          exact ih s' ha hb
    apply hrun_split mergedBytes (c :: (cs ++ sCloses)) kvGlobal.start hsm
    simp only [Monitor.run_cons, hstep_c, Option.bind_some]
    exact hcs_run
  | nil =>
    cases hs_list : sCloses with
    | nil =>
      refine ⟨sm, ?_⟩
      dsimp only [merged]
      rw [hc_list, hs_list]
      simpa using hsm
    | cons s ss' =>
      have hs_eq : s = ⟨.toClient, .close⟩ := hs_all_close s (by rw [hs_list]; simp)
      have hclose_sv : ⟨.toClient, .close⟩ ∈ sv := by
        have hm : s ∈ sCloses := by rw [hs_list]; simp
        rw [← hs_eq]
        simp only [sCloses, List.mem_filter] at hm
        exact (List.mem_filter.mp hm.1).1
      have hnoEof : ⟨.toServer, .eof⟩ ∉ sv := by
        intro heof
        have hc_mem := eofClosed heof
        have hm_cCloses : ⟨.toServer, .close⟩ ∈ cCloses := by
          simp [cCloses, along, Chunk.isByte]
          exact hc_mem
        rw [hc_list] at hm_cCloses
        simp at hm_cCloses
      have hsync := kv_ends_quit_sync serverEnds clientEnds inOrder hclose_sv hnoEof
      have hreq : Spec.reads server = Spec.writes client := hsync.1
      have hsub : along .toServer (sessionBytes .server server) =
          along .toServer (sessionBytes .client client) := by
        refine Spec.chunkBytes_eq_of_bytes
          (fun m hm => ⟨along_mem_dir hm, dataOf_mem_isByte (List.mem_filter.mp hm).1⟩)
          (fun m hm => ⟨along_mem_dir hm, dataOf_mem_isByte (List.mem_filter.mp hm).1⟩) ?_
        simp only [sessionBytes]
        rw [Spec.chunkBytes_toServer_server, Spec.chunkBytes_toServer_client, hreq]
      have hba : ∀ m ∈ mergedBytes, Chunk.isByte m.payload = true := by
        intro m hm
        cases hmd : m.dir
        · have hm' : m ∈ along .toServer mergedBytes := by simp [along, hmd, hm]
          rw [hm_bytes.2] at hm'
          exact dataOf_mem_isByte (List.mem_filter.mp hm').1
        · have hm' : m ∈ along .toClient mergedBytes := by simp [along, hmd, hm]
          rw [hm_bytes.1] at hm'
          exact dataOf_mem_isByte (List.mem_filter.mp hm').1
      have hbb : ∀ m ∈ sessionBytes .server server, Chunk.isByte m.payload = true :=
        fun _ hm => dataOf_mem_isByte hm
      have hrun_prefix : ∀ {a b : List (Msg Chunk)} {s0 s2 : Phase},
          kvGlobal.run s0 (a ++ b) = some s2 → ∃ s1, kvGlobal.run s0 a = some s1 := by
        intro a
        induction a with
        | nil => intro b s0 s2 _; exact ⟨s0, rfl⟩
        | cons x xs ih =>
          intro b s0 s2 hr
          simp only [List.cons_append, Monitor.run_cons] at hr
          cases hx : kvGlobal.step s0 x with
          | none => simp [hx] at hr
          | some s' =>
            simp only [hx, Option.bind_some] at hr
            obtain ⟨s1, hs1⟩ := ih hr
            exact ⟨s1, by simp only [Monitor.run_cons, hx, Option.bind_some]; exact hs1⟩
      have hss_copy := hss
      rw [hsv_eq] at hss_copy
      obtain ⟨s_bytes, hs_bytes⟩ := hrun_prefix hss_copy
      have hmb_eq : mergedBytes = sessionBytes .server server :=
        kvGlobal_bytes_unique_of_run hba hbb hsm hs_bytes
          (hm_bytes.2.trans hsub.symm) hm_bytes.1
      have hnonbyte_eq : sv.filter (fun m => !Chunk.isByte m.payload) = sCloses := by
        have hall_dir : ∀ m ∈ sv.filter (fun m => !Chunk.isByte m.payload), m.dir = .toClient := by
          intro m hm
          simp only [List.mem_filter, Bool.not_eq_true'] at hm
          have hnb : ¬Chunk.isByte m.payload := by simp [hm.2]
          rcases kvPort_server_nonByte hm.1 hnb with rfl | rfl
          · rfl
          · exact absurd hm.1 hnoEof
        have hself : along .toClient (sv.filter (fun m => !Chunk.isByte m.payload)) =
            sv.filter (fun m => !Chunk.isByte m.payload) := by
          simp only [along, List.filter_eq_self]
          intro m hm
          simp [hall_dir m hm]
        rw [← hself, along_filter_comm]
      have hmerged_sv : mergedBytes ++ cCloses ++ sCloses = sv := by
        rw [hc_list, List.append_nil, hmb_eq, ← hnonbyte_eq, ← hsv_eq]
      rw [show merged = mergedBytes ++ cCloses ++ sCloses from rfl, hmerged_sv]
      exact ⟨ss, hss⟩

/-- Compiled-session version of `kv_coupled_ends`: given end-state conformance for the server and
client programs (`kv_ends` and `Client.kvClient_ends`), two traces over an ordered channel where
server EOF implies client close merge (bytes and stream-end `.close` messages) into a trace
accepted by `kvGlobal`. -/
public theorem kv_session_ends {serverMachine clientMachine : Sim.Semantics}
    {serverStart : serverMachine.State} {clientStart : clientMachine.State}
    (serverConforms : ∀ t, serverMachine.PrefixTraces serverStart t → ServerEnds t)
    (clientConforms : ∀ t, clientMachine.PrefixTraces clientStart t → Client.ClientEnds t)
    {server client : List Event} (runs : serverMachine.PrefixTraces serverStart server ∧
      clientMachine.PrefixTraces clientStart client)
    (inOrder : InOrder (sessionBytes .server server) (sessionBytes .client client))
    (eofClosed : ⟨.toServer, .eof⟩ ∈ Monitor.view kvPort .server server →
      ⟨.toServer, .close⟩ ∈ Monitor.view kvPort .client client) :
    ∃ merged,
      Merges merged (Monitor.view kvPort .server server) (Monitor.view kvPort .client client) ∧
      kvGlobal.Accepts merged :=
  kv_coupled_ends (serverConforms server runs.1) (clientConforms client runs.2) inOrder eofClosed

end Millipede.Examples.Kv
