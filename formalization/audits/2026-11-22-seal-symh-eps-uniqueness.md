# A-013 regularized SYMH uniqueness seal audit

Independent Claude Opus proof review `31dc4844-67b1-4ce1-991c-3310a2dbfb8a` checked the cutoff-independent pairing estimate for the actual solutions. The proof starts the reversed adjoint at the terminal datum, uses uniform energy and dissipation, and tests with the smooth difference at the terminal time. The negative Hölder trace differences tend to zero because the prescribed initial data agree.

Independent Claude Opus seal review `feae4464-4192-40da-ad3e-333ede99fbb4` passed on the exact frozen body, provider, root import, and manifest. The approved prefix and suffix, binders, definition closure, and A-013 approval match the original frozen theorem. The provider import closure contains no draft anchor.

| Audited file | SHA-256 |
| --- | --- |
| `Frozen/SYMHEps/IsSYMHEpsSolUnique.lean` | `f9ba5bd1a6b55bf5513664375503ad3584396ed835392154af5b7ff7f9d97c72` |
| `Proofs/SYMHEps/IsSYMHEpsSolUnique.lean` | `ab155570ce8d0a0c144c084681e632d870a9d2ce7981507a1b924f086e6b886a` |
| `frozen-anchors.json` | `e8a6d35dc223731939a42ac52334ae3ae83f92f72baad2d94c0e4c3843f20a9f` |

The source is the uniqueness assertion at `Yang-Mills_Global.tex` L1716–1720. The guard and reviewed graph check passed. The exact ABI is `de4a2f528c825450bd1c21fe065db0f77a589bb74435cf77293d93a458279e60`. The focused build passed in 6,765 jobs, and both exports report `propext`, `Classical.choice`, and `Quot.sound`. The landing PR linked from [issue #94](https://github.com/skycao/SYMH_global_Lean/issues/94) records the full kernel replay on the combined revision.
