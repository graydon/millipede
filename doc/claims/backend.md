# Open claims of the backend

The backend's passes over Lin have no open claims. The branch pass is covered by
`Millipede.Backend.BranchCheck.sound`, register allocation by `Millipede.Backend.AllocCheck.sound`
and `Millipede.Backend.AllocCheck.run_sim`, and the two together by
`Millipede.Backend.runFn_sound`.
