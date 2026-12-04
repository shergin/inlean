/-
Structures and inductive types of the block crossing into Rust, checked against Lean by
`tests/types.rs` and translated by `lean_file!` in `src/lib.rs`.

For every type `X`: `mkX n` builds a value from a seed in Lean, and `digestX x` prints
every field of a value. The Rust test mirrors `mkX` and `digestX`, so each field is checked
in both directions: Lean-built values read in Rust, and Rust-built values read in Lean.
-/

-- Every scalar field type together with object fields, in three declaration orders.

structure AllScalars where
  u8 : UInt8
  name : String
  u16 : UInt16
  i64 : Int64
  flag : Bool
  u32 : UInt32
  n : Nat
  ch : Char
  f64 : Float
  i8 : Int8
  u64 : UInt64
  f32 : Float32
  usz : USize
  i16 : Int16
  isz : ISize
  i32 : Int32
  flag2 : Bool

structure Reversed where
  flag2 : Bool
  i32 : Int32
  isz : ISize
  i16 : Int16
  usz : USize
  f32 : Float32
  u64 : UInt64
  i8 : Int8
  f64 : Float
  ch : Char
  n : Nat
  u32 : UInt32
  flag : Bool
  i64 : Int64
  u16 : UInt16
  name : String
  u8 : UInt8

structure ScalarsOnly where
  a : UInt8
  b : UInt64
  c : UInt16
  d : Float32
  e : Bool
  f : USize
  g : UInt32

def AllScalars.digest (x : AllScalars) : String :=
  s!"{x.u8}|{x.name}|{x.u16}|{x.i64.toUInt64}|{x.flag}|{x.u32}|{x.n}|{x.ch.toNat}|{x.f64.toBits}|{x.i8.toUInt8}|{x.u64}|{x.f32.toBits}|{x.usz}|{x.i16.toUInt16}|{x.isz.toUSize}|{x.i32.toUInt32}|{x.flag2}"

def Reversed.digest (x : Reversed) : String :=
  s!"{x.u8}|{x.name}|{x.u16}|{x.i64.toUInt64}|{x.flag}|{x.u32}|{x.n}|{x.ch.toNat}|{x.f64.toBits}|{x.i8.toUInt8}|{x.u64}|{x.f32.toBits}|{x.usz}|{x.i16.toUInt16}|{x.isz.toUSize}|{x.i32.toUInt32}|{x.flag2}"

def ScalarsOnly.digest (x : ScalarsOnly) : String :=
  s!"{x.a}|{x.b}|{x.c}|{x.d.toBits}|{x.e}|{x.f}|{x.g}"

def mkAllScalars (n : Nat) : AllScalars :=
  { u8 := (n * 7).toUInt8, name := "é" ++ toString n ++ "🦀", u16 := (n * 31).toUInt16,
    i64 := -(Int64.ofNat (n * 1000003)), flag := n % 2 == 0, u32 := (n * 2654435761).toUInt32,
    n := n * n * n * 1000000007, ch := Char.ofNat (0x3b1 + n % 20), f64 := Float.ofNat n / 3.0,
    i8 := -(Int8.ofNat n), u64 := (n * 11400714819323198485).toUInt64,
    f32 := (Float.ofNat n).toFloat32 * 0.5, usz := (n * 3).toUSize, i16 := -(Int16.ofNat (n * 13)),
    isz := -(ISize.ofNat (n * 17)), i32 := -(Int32.ofNat (n * 100003)), flag2 := n % 3 == 0 }

def mkReversed (n : Nat) : Reversed :=
  let a := mkAllScalars n
  { flag2 := a.flag2, i32 := a.i32, isz := a.isz, i16 := a.i16, usz := a.usz, f32 := a.f32, u64 := a.u64,
    i8 := a.i8, f64 := a.f64, ch := a.ch, n := a.n, u32 := a.u32, flag := a.flag, i64 := a.i64, u16 := a.u16,
    name := a.name, u8 := a.u8 }

def mkScalarsOnly (n : Nat) : ScalarsOnly :=
  { a := (n + 1).toUInt8, b := (n * 11400714819323198485).toUInt64, c := (n * 77).toUInt16,
    d := (Float.ofNat n).toFloat32 / 7.0, e := n % 2 == 1, f := (n * 5).toUSize, g := (n * 2654435761).toUInt32 }

@[export ty_mk_all_scalars] def mkAllScalarsE (n : Nat) : AllScalars := mkAllScalars n
@[export ty_digest_all_scalars] def digestAllScalars (x : AllScalars) : String := x.digest
@[export ty_mk_reversed] def mkReversedE (n : Nat) : Reversed := mkReversed n
@[export ty_digest_reversed] def digestReversed (x : Reversed) : String := x.digest
@[export ty_mk_scalars_only] def mkScalarsOnlyE (n : Nat) : ScalarsOnly := mkScalarsOnly n
@[export ty_digest_scalars_only] def digestScalarsOnly (x : ScalarsOnly) : String := x.digest

-- Enum-like types: 1, 2, 3 and 300 constructors.

inductive Solo | only
inductive Two | yes | no
inductive Color | red | green | blue
inductive Big
  | c0
  | c1
  | c2
  | c3
  | c4
  | c5
  | c6
  | c7
  | c8
  | c9
  | c10
  | c11
  | c12
  | c13
  | c14
  | c15
  | c16
  | c17
  | c18
  | c19
  | c20
  | c21
  | c22
  | c23
  | c24
  | c25
  | c26
  | c27
  | c28
  | c29
  | c30
  | c31
  | c32
  | c33
  | c34
  | c35
  | c36
  | c37
  | c38
  | c39
  | c40
  | c41
  | c42
  | c43
  | c44
  | c45
  | c46
  | c47
  | c48
  | c49
  | c50
  | c51
  | c52
  | c53
  | c54
  | c55
  | c56
  | c57
  | c58
  | c59
  | c60
  | c61
  | c62
  | c63
  | c64
  | c65
  | c66
  | c67
  | c68
  | c69
  | c70
  | c71
  | c72
  | c73
  | c74
  | c75
  | c76
  | c77
  | c78
  | c79
  | c80
  | c81
  | c82
  | c83
  | c84
  | c85
  | c86
  | c87
  | c88
  | c89
  | c90
  | c91
  | c92
  | c93
  | c94
  | c95
  | c96
  | c97
  | c98
  | c99
  | c100
  | c101
  | c102
  | c103
  | c104
  | c105
  | c106
  | c107
  | c108
  | c109
  | c110
  | c111
  | c112
  | c113
  | c114
  | c115
  | c116
  | c117
  | c118
  | c119
  | c120
  | c121
  | c122
  | c123
  | c124
  | c125
  | c126
  | c127
  | c128
  | c129
  | c130
  | c131
  | c132
  | c133
  | c134
  | c135
  | c136
  | c137
  | c138
  | c139
  | c140
  | c141
  | c142
  | c143
  | c144
  | c145
  | c146
  | c147
  | c148
  | c149
  | c150
  | c151
  | c152
  | c153
  | c154
  | c155
  | c156
  | c157
  | c158
  | c159
  | c160
  | c161
  | c162
  | c163
  | c164
  | c165
  | c166
  | c167
  | c168
  | c169
  | c170
  | c171
  | c172
  | c173
  | c174
  | c175
  | c176
  | c177
  | c178
  | c179
  | c180
  | c181
  | c182
  | c183
  | c184
  | c185
  | c186
  | c187
  | c188
  | c189
  | c190
  | c191
  | c192
  | c193
  | c194
  | c195
  | c196
  | c197
  | c198
  | c199
  | c200
  | c201
  | c202
  | c203
  | c204
  | c205
  | c206
  | c207
  | c208
  | c209
  | c210
  | c211
  | c212
  | c213
  | c214
  | c215
  | c216
  | c217
  | c218
  | c219
  | c220
  | c221
  | c222
  | c223
  | c224
  | c225
  | c226
  | c227
  | c228
  | c229
  | c230
  | c231
  | c232
  | c233
  | c234
  | c235
  | c236
  | c237
  | c238
  | c239
  | c240
  | c241
  | c242
  | c243
  | c244
  | c245
  | c246
  | c247
  | c248
  | c249
  | c250
  | c251
  | c252
  | c253
  | c254
  | c255
  | c256
  | c257
  | c258
  | c259
  | c260
  | c261
  | c262
  | c263
  | c264
  | c265
  | c266
  | c267
  | c268
  | c269
  | c270
  | c271
  | c272
  | c273
  | c274
  | c275
  | c276
  | c277
  | c278
  | c279
  | c280
  | c281
  | c282
  | c283
  | c284
  | c285
  | c286
  | c287
  | c288
  | c289
  | c290
  | c291
  | c292
  | c293
  | c294
  | c295
  | c296
  | c297
  | c298
  | c299

def Solo.digest (_ : Solo) : String := "Only"
def Two.digest (x : Two) : String := match x with | .yes => "Yes" | .no => "No"
def Color.digest (x : Color) : String := match x with | .red => "Red" | .green => "Green" | .blue => "Blue"
def Big.digest (x : Big) : String :=
  match x with
  | .c0 => "C0"
  | .c1 => "C1"
  | .c2 => "C2"
  | .c3 => "C3"
  | .c4 => "C4"
  | .c5 => "C5"
  | .c6 => "C6"
  | .c7 => "C7"
  | .c8 => "C8"
  | .c9 => "C9"
  | .c10 => "C10"
  | .c11 => "C11"
  | .c12 => "C12"
  | .c13 => "C13"
  | .c14 => "C14"
  | .c15 => "C15"
  | .c16 => "C16"
  | .c17 => "C17"
  | .c18 => "C18"
  | .c19 => "C19"
  | .c20 => "C20"
  | .c21 => "C21"
  | .c22 => "C22"
  | .c23 => "C23"
  | .c24 => "C24"
  | .c25 => "C25"
  | .c26 => "C26"
  | .c27 => "C27"
  | .c28 => "C28"
  | .c29 => "C29"
  | .c30 => "C30"
  | .c31 => "C31"
  | .c32 => "C32"
  | .c33 => "C33"
  | .c34 => "C34"
  | .c35 => "C35"
  | .c36 => "C36"
  | .c37 => "C37"
  | .c38 => "C38"
  | .c39 => "C39"
  | .c40 => "C40"
  | .c41 => "C41"
  | .c42 => "C42"
  | .c43 => "C43"
  | .c44 => "C44"
  | .c45 => "C45"
  | .c46 => "C46"
  | .c47 => "C47"
  | .c48 => "C48"
  | .c49 => "C49"
  | .c50 => "C50"
  | .c51 => "C51"
  | .c52 => "C52"
  | .c53 => "C53"
  | .c54 => "C54"
  | .c55 => "C55"
  | .c56 => "C56"
  | .c57 => "C57"
  | .c58 => "C58"
  | .c59 => "C59"
  | .c60 => "C60"
  | .c61 => "C61"
  | .c62 => "C62"
  | .c63 => "C63"
  | .c64 => "C64"
  | .c65 => "C65"
  | .c66 => "C66"
  | .c67 => "C67"
  | .c68 => "C68"
  | .c69 => "C69"
  | .c70 => "C70"
  | .c71 => "C71"
  | .c72 => "C72"
  | .c73 => "C73"
  | .c74 => "C74"
  | .c75 => "C75"
  | .c76 => "C76"
  | .c77 => "C77"
  | .c78 => "C78"
  | .c79 => "C79"
  | .c80 => "C80"
  | .c81 => "C81"
  | .c82 => "C82"
  | .c83 => "C83"
  | .c84 => "C84"
  | .c85 => "C85"
  | .c86 => "C86"
  | .c87 => "C87"
  | .c88 => "C88"
  | .c89 => "C89"
  | .c90 => "C90"
  | .c91 => "C91"
  | .c92 => "C92"
  | .c93 => "C93"
  | .c94 => "C94"
  | .c95 => "C95"
  | .c96 => "C96"
  | .c97 => "C97"
  | .c98 => "C98"
  | .c99 => "C99"
  | .c100 => "C100"
  | .c101 => "C101"
  | .c102 => "C102"
  | .c103 => "C103"
  | .c104 => "C104"
  | .c105 => "C105"
  | .c106 => "C106"
  | .c107 => "C107"
  | .c108 => "C108"
  | .c109 => "C109"
  | .c110 => "C110"
  | .c111 => "C111"
  | .c112 => "C112"
  | .c113 => "C113"
  | .c114 => "C114"
  | .c115 => "C115"
  | .c116 => "C116"
  | .c117 => "C117"
  | .c118 => "C118"
  | .c119 => "C119"
  | .c120 => "C120"
  | .c121 => "C121"
  | .c122 => "C122"
  | .c123 => "C123"
  | .c124 => "C124"
  | .c125 => "C125"
  | .c126 => "C126"
  | .c127 => "C127"
  | .c128 => "C128"
  | .c129 => "C129"
  | .c130 => "C130"
  | .c131 => "C131"
  | .c132 => "C132"
  | .c133 => "C133"
  | .c134 => "C134"
  | .c135 => "C135"
  | .c136 => "C136"
  | .c137 => "C137"
  | .c138 => "C138"
  | .c139 => "C139"
  | .c140 => "C140"
  | .c141 => "C141"
  | .c142 => "C142"
  | .c143 => "C143"
  | .c144 => "C144"
  | .c145 => "C145"
  | .c146 => "C146"
  | .c147 => "C147"
  | .c148 => "C148"
  | .c149 => "C149"
  | .c150 => "C150"
  | .c151 => "C151"
  | .c152 => "C152"
  | .c153 => "C153"
  | .c154 => "C154"
  | .c155 => "C155"
  | .c156 => "C156"
  | .c157 => "C157"
  | .c158 => "C158"
  | .c159 => "C159"
  | .c160 => "C160"
  | .c161 => "C161"
  | .c162 => "C162"
  | .c163 => "C163"
  | .c164 => "C164"
  | .c165 => "C165"
  | .c166 => "C166"
  | .c167 => "C167"
  | .c168 => "C168"
  | .c169 => "C169"
  | .c170 => "C170"
  | .c171 => "C171"
  | .c172 => "C172"
  | .c173 => "C173"
  | .c174 => "C174"
  | .c175 => "C175"
  | .c176 => "C176"
  | .c177 => "C177"
  | .c178 => "C178"
  | .c179 => "C179"
  | .c180 => "C180"
  | .c181 => "C181"
  | .c182 => "C182"
  | .c183 => "C183"
  | .c184 => "C184"
  | .c185 => "C185"
  | .c186 => "C186"
  | .c187 => "C187"
  | .c188 => "C188"
  | .c189 => "C189"
  | .c190 => "C190"
  | .c191 => "C191"
  | .c192 => "C192"
  | .c193 => "C193"
  | .c194 => "C194"
  | .c195 => "C195"
  | .c196 => "C196"
  | .c197 => "C197"
  | .c198 => "C198"
  | .c199 => "C199"
  | .c200 => "C200"
  | .c201 => "C201"
  | .c202 => "C202"
  | .c203 => "C203"
  | .c204 => "C204"
  | .c205 => "C205"
  | .c206 => "C206"
  | .c207 => "C207"
  | .c208 => "C208"
  | .c209 => "C209"
  | .c210 => "C210"
  | .c211 => "C211"
  | .c212 => "C212"
  | .c213 => "C213"
  | .c214 => "C214"
  | .c215 => "C215"
  | .c216 => "C216"
  | .c217 => "C217"
  | .c218 => "C218"
  | .c219 => "C219"
  | .c220 => "C220"
  | .c221 => "C221"
  | .c222 => "C222"
  | .c223 => "C223"
  | .c224 => "C224"
  | .c225 => "C225"
  | .c226 => "C226"
  | .c227 => "C227"
  | .c228 => "C228"
  | .c229 => "C229"
  | .c230 => "C230"
  | .c231 => "C231"
  | .c232 => "C232"
  | .c233 => "C233"
  | .c234 => "C234"
  | .c235 => "C235"
  | .c236 => "C236"
  | .c237 => "C237"
  | .c238 => "C238"
  | .c239 => "C239"
  | .c240 => "C240"
  | .c241 => "C241"
  | .c242 => "C242"
  | .c243 => "C243"
  | .c244 => "C244"
  | .c245 => "C245"
  | .c246 => "C246"
  | .c247 => "C247"
  | .c248 => "C248"
  | .c249 => "C249"
  | .c250 => "C250"
  | .c251 => "C251"
  | .c252 => "C252"
  | .c253 => "C253"
  | .c254 => "C254"
  | .c255 => "C255"
  | .c256 => "C256"
  | .c257 => "C257"
  | .c258 => "C258"
  | .c259 => "C259"
  | .c260 => "C260"
  | .c261 => "C261"
  | .c262 => "C262"
  | .c263 => "C263"
  | .c264 => "C264"
  | .c265 => "C265"
  | .c266 => "C266"
  | .c267 => "C267"
  | .c268 => "C268"
  | .c269 => "C269"
  | .c270 => "C270"
  | .c271 => "C271"
  | .c272 => "C272"
  | .c273 => "C273"
  | .c274 => "C274"
  | .c275 => "C275"
  | .c276 => "C276"
  | .c277 => "C277"
  | .c278 => "C278"
  | .c279 => "C279"
  | .c280 => "C280"
  | .c281 => "C281"
  | .c282 => "C282"
  | .c283 => "C283"
  | .c284 => "C284"
  | .c285 => "C285"
  | .c286 => "C286"
  | .c287 => "C287"
  | .c288 => "C288"
  | .c289 => "C289"
  | .c290 => "C290"
  | .c291 => "C291"
  | .c292 => "C292"
  | .c293 => "C293"
  | .c294 => "C294"
  | .c295 => "C295"
  | .c296 => "C296"
  | .c297 => "C297"
  | .c298 => "C298"
  | .c299 => "C299"

def mkTwo (n : Nat) : Two := if n % 2 == 0 then .yes else .no
def mkColor (n : Nat) : Color := match n % 3 with | 0 => .red | 1 => .green | _ => .blue
def bigOf (k : Nat) : Big :=
  match k % 300 with
  | 0 => .c0
  | 1 => .c1
  | 2 => .c2
  | 3 => .c3
  | 4 => .c4
  | 5 => .c5
  | 6 => .c6
  | 7 => .c7
  | 8 => .c8
  | 9 => .c9
  | 10 => .c10
  | 11 => .c11
  | 12 => .c12
  | 13 => .c13
  | 14 => .c14
  | 15 => .c15
  | 16 => .c16
  | 17 => .c17
  | 18 => .c18
  | 19 => .c19
  | 20 => .c20
  | 21 => .c21
  | 22 => .c22
  | 23 => .c23
  | 24 => .c24
  | 25 => .c25
  | 26 => .c26
  | 27 => .c27
  | 28 => .c28
  | 29 => .c29
  | 30 => .c30
  | 31 => .c31
  | 32 => .c32
  | 33 => .c33
  | 34 => .c34
  | 35 => .c35
  | 36 => .c36
  | 37 => .c37
  | 38 => .c38
  | 39 => .c39
  | 40 => .c40
  | 41 => .c41
  | 42 => .c42
  | 43 => .c43
  | 44 => .c44
  | 45 => .c45
  | 46 => .c46
  | 47 => .c47
  | 48 => .c48
  | 49 => .c49
  | 50 => .c50
  | 51 => .c51
  | 52 => .c52
  | 53 => .c53
  | 54 => .c54
  | 55 => .c55
  | 56 => .c56
  | 57 => .c57
  | 58 => .c58
  | 59 => .c59
  | 60 => .c60
  | 61 => .c61
  | 62 => .c62
  | 63 => .c63
  | 64 => .c64
  | 65 => .c65
  | 66 => .c66
  | 67 => .c67
  | 68 => .c68
  | 69 => .c69
  | 70 => .c70
  | 71 => .c71
  | 72 => .c72
  | 73 => .c73
  | 74 => .c74
  | 75 => .c75
  | 76 => .c76
  | 77 => .c77
  | 78 => .c78
  | 79 => .c79
  | 80 => .c80
  | 81 => .c81
  | 82 => .c82
  | 83 => .c83
  | 84 => .c84
  | 85 => .c85
  | 86 => .c86
  | 87 => .c87
  | 88 => .c88
  | 89 => .c89
  | 90 => .c90
  | 91 => .c91
  | 92 => .c92
  | 93 => .c93
  | 94 => .c94
  | 95 => .c95
  | 96 => .c96
  | 97 => .c97
  | 98 => .c98
  | 99 => .c99
  | 100 => .c100
  | 101 => .c101
  | 102 => .c102
  | 103 => .c103
  | 104 => .c104
  | 105 => .c105
  | 106 => .c106
  | 107 => .c107
  | 108 => .c108
  | 109 => .c109
  | 110 => .c110
  | 111 => .c111
  | 112 => .c112
  | 113 => .c113
  | 114 => .c114
  | 115 => .c115
  | 116 => .c116
  | 117 => .c117
  | 118 => .c118
  | 119 => .c119
  | 120 => .c120
  | 121 => .c121
  | 122 => .c122
  | 123 => .c123
  | 124 => .c124
  | 125 => .c125
  | 126 => .c126
  | 127 => .c127
  | 128 => .c128
  | 129 => .c129
  | 130 => .c130
  | 131 => .c131
  | 132 => .c132
  | 133 => .c133
  | 134 => .c134
  | 135 => .c135
  | 136 => .c136
  | 137 => .c137
  | 138 => .c138
  | 139 => .c139
  | 140 => .c140
  | 141 => .c141
  | 142 => .c142
  | 143 => .c143
  | 144 => .c144
  | 145 => .c145
  | 146 => .c146
  | 147 => .c147
  | 148 => .c148
  | 149 => .c149
  | 150 => .c150
  | 151 => .c151
  | 152 => .c152
  | 153 => .c153
  | 154 => .c154
  | 155 => .c155
  | 156 => .c156
  | 157 => .c157
  | 158 => .c158
  | 159 => .c159
  | 160 => .c160
  | 161 => .c161
  | 162 => .c162
  | 163 => .c163
  | 164 => .c164
  | 165 => .c165
  | 166 => .c166
  | 167 => .c167
  | 168 => .c168
  | 169 => .c169
  | 170 => .c170
  | 171 => .c171
  | 172 => .c172
  | 173 => .c173
  | 174 => .c174
  | 175 => .c175
  | 176 => .c176
  | 177 => .c177
  | 178 => .c178
  | 179 => .c179
  | 180 => .c180
  | 181 => .c181
  | 182 => .c182
  | 183 => .c183
  | 184 => .c184
  | 185 => .c185
  | 186 => .c186
  | 187 => .c187
  | 188 => .c188
  | 189 => .c189
  | 190 => .c190
  | 191 => .c191
  | 192 => .c192
  | 193 => .c193
  | 194 => .c194
  | 195 => .c195
  | 196 => .c196
  | 197 => .c197
  | 198 => .c198
  | 199 => .c199
  | 200 => .c200
  | 201 => .c201
  | 202 => .c202
  | 203 => .c203
  | 204 => .c204
  | 205 => .c205
  | 206 => .c206
  | 207 => .c207
  | 208 => .c208
  | 209 => .c209
  | 210 => .c210
  | 211 => .c211
  | 212 => .c212
  | 213 => .c213
  | 214 => .c214
  | 215 => .c215
  | 216 => .c216
  | 217 => .c217
  | 218 => .c218
  | 219 => .c219
  | 220 => .c220
  | 221 => .c221
  | 222 => .c222
  | 223 => .c223
  | 224 => .c224
  | 225 => .c225
  | 226 => .c226
  | 227 => .c227
  | 228 => .c228
  | 229 => .c229
  | 230 => .c230
  | 231 => .c231
  | 232 => .c232
  | 233 => .c233
  | 234 => .c234
  | 235 => .c235
  | 236 => .c236
  | 237 => .c237
  | 238 => .c238
  | 239 => .c239
  | 240 => .c240
  | 241 => .c241
  | 242 => .c242
  | 243 => .c243
  | 244 => .c244
  | 245 => .c245
  | 246 => .c246
  | 247 => .c247
  | 248 => .c248
  | 249 => .c249
  | 250 => .c250
  | 251 => .c251
  | 252 => .c252
  | 253 => .c253
  | 254 => .c254
  | 255 => .c255
  | 256 => .c256
  | 257 => .c257
  | 258 => .c258
  | 259 => .c259
  | 260 => .c260
  | 261 => .c261
  | 262 => .c262
  | 263 => .c263
  | 264 => .c264
  | 265 => .c265
  | 266 => .c266
  | 267 => .c267
  | 268 => .c268
  | 269 => .c269
  | 270 => .c270
  | 271 => .c271
  | 272 => .c272
  | 273 => .c273
  | 274 => .c274
  | 275 => .c275
  | 276 => .c276
  | 277 => .c277
  | 278 => .c278
  | 279 => .c279
  | 280 => .c280
  | 281 => .c281
  | 282 => .c282
  | 283 => .c283
  | 284 => .c284
  | 285 => .c285
  | 286 => .c286
  | 287 => .c287
  | 288 => .c288
  | 289 => .c289
  | 290 => .c290
  | 291 => .c291
  | 292 => .c292
  | 293 => .c293
  | 294 => .c294
  | 295 => .c295
  | 296 => .c296
  | 297 => .c297
  | 298 => .c298
  | _ => .c299

@[export ty_mk_solo] def mkSoloE (_ : Nat) : Solo := .only
@[export ty_digest_solo] def digestSolo (x : Solo) : String := x.digest
@[export ty_mk_two] def mkTwoE (n : Nat) : Two := mkTwo n
@[export ty_digest_two] def digestTwo (x : Two) : String := x.digest
@[export ty_mk_color] def mkColorE (n : Nat) : Color := mkColor n
@[export ty_digest_color] def digestColor (x : Color) : String := x.digest
@[export ty_mk_big] def mkBigE (n : Nat) : Big := bigOf n
@[export ty_digest_big] def digestBig (x : Big) : String := x.digest

structure Enums where
  solo : Solo
  two : Two
  tag : UInt8
  color : Color
  big : Big
  colors : Array Color
  bigs : Array Big
  maybeBig : Option Big
  maybeTwo : Option Two
  pair : Color × Big
  last : Big

def Enums.digest (x : Enums) : String :=
  let cs := ",".intercalate (x.colors.toList.map Color.digest)
  let bs := ",".intercalate (x.bigs.toList.map Big.digest)
  let mb := match x.maybeBig with | some b => b.digest | none => "none"
  let mt := match x.maybeTwo with | some t => t.digest | none => "none"
  s!"{x.solo.digest}|{x.two.digest}|{x.tag}|{x.color.digest}|{x.big.digest}|[{cs}]|[{bs}]|{mb}|{mt}|{x.pair.1.digest},{x.pair.2.digest}|{x.last.digest}"

def mkEnums (n : Nat) : Enums :=
  { solo := .only, two := mkTwo n, tag := (n * 3).toUInt8, color := mkColor n, big := bigOf (n * 37),
    colors := (List.range (n % 5)).toArray.map (fun i => mkColor (n + i)),
    bigs := (List.range (n % 4)).toArray.map (fun i => bigOf (n * 11 + i * 101)),
    maybeBig := if n % 2 == 0 then some (bigOf (n + 255)) else none,
    maybeTwo := if n % 3 == 0 then none else some (mkTwo (n + 1)),
    pair := (mkColor (n + 2), bigOf (n * 7 + 299)), last := bigOf (n + 256) }

@[export ty_mk_enums] def mkEnumsE (n : Nat) : Enums := mkEnums n
@[export ty_digest_enums] def digestEnums (x : Enums) : String := x.digest

-- Trivial structures: over a scalar, a `Nat`, a `String`, another structure, and nested.

structure Point where
  x : Int32
  y : Int32

structure Cents where
  amount : UInt64

structure UserId where
  id : Nat

structure Label where
  text : String

structure Wrapped where
  inner : Point

structure Deep where
  cents : Cents

structure Account where
  id : UserId
  balance : Cents
  label : Label
  wrapped : Wrapped
  deep : Deep
  history : Array Cents
  ids : Array UserId
  maybeLabel : Option Label
  deeps : Array Deep

def Point.digest (p : Point) : String := s!"({p.x.toUInt32},{p.y.toUInt32})"
def Account.digest (a : Account) : String :=
  let hs := ",".intercalate (a.history.toList.map (fun c => toString c.amount))
  let is := ",".intercalate (a.ids.toList.map (fun u => toString u.id))
  let ml := match a.maybeLabel with | some l => l.text | none => "none"
  let ds := ",".intercalate (a.deeps.toList.map (fun d => toString d.cents.amount))
  s!"{a.id.id}|{a.balance.amount}|{a.label.text}|{a.wrapped.inner.digest}|{a.deep.cents.amount}|[{hs}]|[{is}]|{ml}|[{ds}]"

def mkPoint (n : Nat) : Point := { x := Int32.ofNat (n * 7) - 1000, y := -(Int32.ofNat (n * n)) }

def mkAccount (n : Nat) : Account :=
  { id := ⟨n * 1000000000000000000000⟩, balance := ⟨(n * 11400714819323198485).toUInt64⟩,
    label := ⟨"acct-" ++ toString n ++ "-ü"⟩, wrapped := ⟨mkPoint n⟩, deep := ⟨⟨(n + 5).toUInt64⟩⟩,
    history := (List.range (n % 4)).toArray.map (fun i => ⟨(i * n).toUInt64⟩),
    ids := (List.range (n % 3)).toArray.map (fun i => ⟨i + n * n * n * n⟩),
    maybeLabel := if n % 2 == 0 then some ⟨"m" ++ toString n⟩ else none,
    deeps := (List.range (n % 3)).toArray.map (fun i => ⟨⟨(i + n).toUInt64⟩⟩) }

@[export ty_mk_account] def mkAccountE (n : Nat) : Account := mkAccount n
@[export ty_digest_account] def digestAccount (a : Account) : String := a.digest
@[export ty_mk_cents] def mkCentsE (n : Nat) : Cents := ⟨(n * 11400714819323198485).toUInt64⟩
@[export ty_digest_cents] def digestCents (c : Cents) : String := toString c.amount
@[export ty_mk_user_id] def mkUserIdE (n : Nat) : UserId := ⟨n * 1000000000000000000000⟩
@[export ty_digest_user_id] def digestUserId (u : UserId) : String := toString u.id
@[export ty_mk_label] def mkLabelE (n : Nat) : Label := ⟨"acct-" ++ toString n ++ "-ü"⟩
@[export ty_digest_label] def digestLabel (l : Label) : String := l.text
@[export ty_mk_wrapped] def mkWrappedE (n : Nat) : Wrapped := ⟨mkPoint n⟩
@[export ty_digest_wrapped] def digestWrapped (w : Wrapped) : String := w.inner.digest
@[export ty_mk_deep] def mkDeepE (n : Nat) : Deep := ⟨⟨(n + 5).toUInt64⟩⟩
@[export ty_digest_deep] def digestDeep (d : Deep) : String := toString d.cents.amount

-- A sum type whose constructors have different layouts.

inductive Shape
  | circle (r : Float)
  | rect (w h : UInt32) (label : String)
  | poly (pts : Array Point) (closed : Bool)
  | dot
  | tagged (n : Nat) (c : Char) (k : Int16) (b : UInt8) (z : USize)

def Shape.digest : Shape → String
  | .circle r => s!"circle {r.toBits}"
  | .rect w h l => s!"rect {w} {h} {l}"
  | .poly pts closed => s!"poly [{",".intercalate (pts.toList.map Point.digest)}] {closed}"
  | .dot => "dot"
  | .tagged n c k b z => s!"tagged {n} {c.toNat} {k.toUInt16} {b} {z}"

def mkShape (n : Nat) : Shape :=
  match n % 5 with
  | 0 => .circle (Float.ofNat n / 7.0)
  | 1 => .rect (n * 3).toUInt32 (n * 5).toUInt32 ("r" ++ toString n)
  | 2 => .poly ((List.range (n % 4)).toArray.map (fun i => mkPoint (n + i))) (n % 2 == 0)
  | 3 => .dot
  | _ => .tagged (n * n * 99999999999) (Char.ofNat (0x1f600 + n % 50)) (-(Int16.ofNat n)) (n * 9).toUInt8 (n * 1234567).toUSize

@[export ty_mk_shape] def mkShapeE (n : Nat) : Shape := mkShape n
@[export ty_digest_shape] def digestShape (s : Shape) : String := s.digest

-- Recursive types: list-like, tree-like, a rose tree through an array, mutual recursion.

inductive MyList
  | nil
  | cons (head : Nat) (tail : MyList)

inductive Tree
  | leaf
  | node (left : Tree) (value : UInt32) (right : Tree)

inductive Rose
  | rose (label : String) (kids : Array Rose)

mutual
  inductive Expr
    | num (n : Nat)
    | add (a b : Expr)
    | block (s : Stmt)
  inductive Stmt
    | ret (e : Expr)
    | seq (a b : Stmt)
    | skip
end

def MyList.digest : MyList → String
  | .nil => "nil"
  | .cons h t => toString h ++ "::" ++ t.digest

def Tree.digest : Tree → String
  | .leaf => "."
  | .node l v r => "(" ++ l.digest ++ " " ++ toString v ++ " " ++ r.digest ++ ")"

partial def Rose.digest : Rose → String
  | .rose l kids => l ++ "[" ++ ",".intercalate (kids.toList.map Rose.digest) ++ "]"

mutual
  def Expr.digest : Expr → String
    | .num n => toString n
    | .add a b => "(" ++ a.digest ++ "+" ++ b.digest ++ ")"
    | .block s => "{" ++ s.digest ++ "}"
  def Stmt.digest : Stmt → String
    | .ret e => "ret " ++ e.digest
    | .seq a b => a.digest ++ ";" ++ b.digest
    | .skip => "skip"
end

def mkMyList : Nat → MyList
  | 0 => .nil
  | k + 1 => .cons (k * k * 1000000000007) (mkMyList k)

def mkTree : Nat → Nat → Tree
  | 0, _ => .leaf
  | d + 1, s => .node (mkTree d (s * 2)) (s * 2654435761).toUInt32 (mkTree (d / 2) (s * 2 + 1))

def mkRose : Nat → Nat → Rose
  | 0, s => .rose ("leaf" ++ toString s) #[]
  | d + 1, s => .rose ("n" ++ toString s) ((List.range (s % 3 + 1)).toArray.map (fun i => mkRose d (s * 3 + i)))

mutual
  def mkExpr : Nat → Nat → Expr
    | 0, s => .num (s * 1000000000000)
    | d + 1, s => if s % 2 == 0 then .add (mkExpr d (s + 1)) (mkExpr d (s + 2)) else .block (mkStmt d s)
  def mkStmt : Nat → Nat → Stmt
    | 0, _ => .skip
    | d + 1, s => if s % 3 == 0 then .seq (mkStmt d (s + 1)) (.ret (mkExpr d s)) else .ret (mkExpr d (s + 5))
end

@[export ty_mk_my_list] def mkMyListE (n : Nat) : MyList := mkMyList (n % 8)
@[export ty_digest_my_list] def digestMyList (l : MyList) : String := l.digest
@[export ty_mk_tree] def mkTreeE (n : Nat) : Tree := mkTree (n % 5) n
@[export ty_digest_tree] def digestTree (t : Tree) : String := t.digest
@[export ty_mk_rose] def mkRoseE (n : Nat) : Rose := mkRose (n % 3) n
@[export ty_digest_rose] def digestRose (r : Rose) : String := r.digest
@[export ty_mk_expr] def mkExprE (n : Nat) : Expr := mkExpr (n % 4) n
@[export ty_digest_expr] def digestExpr (e : Expr) : String := e.digest

-- Arrays and options of all of the above, in one structure.

structure Bag where
  all : Array AllScalars
  rev : Option Reversed
  only : Array ScalarsOnly
  enums : Option Enums
  accounts : Array Account
  shapes : Array Shape
  maybeShape : Option Shape
  trees : Array Tree
  lists : Option MyList
  roses : Array Rose
  exprs : Array (Expr × Stmt)

def optDigest {α : Type} (f : α → String) : Option α → String
  | some x => "some " ++ f x
  | none => "none"

def arrDigest {α : Type} (f : α → String) (xs : Array α) : String := "[" ++ ";".intercalate (xs.toList.map f) ++ "]"

def Bag.digest (b : Bag) : String :=
  String.intercalate "#" [arrDigest AllScalars.digest b.all, optDigest Reversed.digest b.rev,
    arrDigest ScalarsOnly.digest b.only, optDigest Enums.digest b.enums, arrDigest Account.digest b.accounts,
    arrDigest Shape.digest b.shapes, optDigest Shape.digest b.maybeShape, arrDigest Tree.digest b.trees,
    optDigest MyList.digest b.lists, arrDigest Rose.digest b.roses,
    arrDigest (fun p => p.1.digest ++ "/" ++ p.2.digest) b.exprs]

def mkBag (n : Nat) : Bag :=
  let k := n % 3
  { all := (List.range k).toArray.map (fun i => mkAllScalars (n + i)),
    rev := if n % 2 == 0 then some (mkReversed n) else none,
    only := (List.range k).toArray.map (fun i => mkScalarsOnly (n * 2 + i)),
    enums := if n % 2 == 1 then some (mkEnums n) else none,
    accounts := (List.range k).toArray.map (fun i => mkAccount (n + i)),
    shapes := (List.range 5).toArray.map (fun i => mkShape (n + i)),
    maybeShape := if n % 3 == 0 then none else some (mkShape (n * 7)),
    trees := (List.range k).toArray.map (fun i => mkTree (i + 1) n),
    lists := if n % 2 == 0 then some (mkMyList (n % 4)) else none,
    roses := (List.range k).toArray.map (fun i => mkRose i n),
    exprs := (List.range k).toArray.map (fun i => (mkExpr (i + 1) n, mkStmt (i + 1) (n + 1))) }

@[export ty_mk_bag] def mkBagE (n : Nat) : Bag := mkBag n
@[export ty_digest_bag] def digestBag (b : Bag) : String := b.digest

-- Direct (unboxed) enum-like and trivial parameters next to others.

@[export ty_mixed_direct]
def mixedDirect (c : Color) (b : Big) (t : Two) (cents : Cents) (u : UserId) (l : Label) (d : Deep) : String :=
  s!"{c.digest}|{b.digest}|{t.digest}|{cents.amount}|{u.id}|{l.text}|{d.cents.amount}"
