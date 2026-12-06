# Open claims of the elaborator

The library's elaborator in `Millipede/Meta/` defines no open claim of its own. Each `mp def`
whose theorem `f.denote_eq` is not proved when it is defined adds the claim
`f.denote_eq.Statement`, which says that the meaning of `f.core` agrees with the normal form `f`
whenever the meanings of the callees agree with theirs, and that claim is listed in the file of
the area that defines `f`. `#mp_open` lists the theorems a module's functions are missing.

`mp def` proves `f.denote_eq` by evaluating the Core term symbolically next to the normal form.
The proof covers bodies without loops, with calls, references, structures and `match`, as the
functions of `Millipede/Tests/Meta.lean` show, and it does not yet cover loops, so every function
with a loop adds its claim. A function that calls an extern has no normal form, so it has no
`f.denote_eq`, and its safety goal is proved on its Core term alone.
