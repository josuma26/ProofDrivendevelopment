import Proofs.Regexdemo
/-! Non-vacuity witnesses: for each spec whose premise is "the run succeeded" (untestable by the
falsifier), a concrete database where the premise holds and the conclusion does real work.
Checked on every build; a spec whose premise could never hold would make one of these fail. -/

-- regexdemo: both patterns accept real inputs
#guard ts.regexdemo.isPlainAmount " 12.50 "
#guard ts.regexdemo.isHexColor "#a1B2c3"
#guard !ts.regexdemo.isHexColor "#a1B2c"
