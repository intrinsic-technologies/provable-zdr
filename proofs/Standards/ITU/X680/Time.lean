/-!
# UTCTime and GeneralizedTime

Values of the useful types GeneralizedTime (X.680 (02/2021) clause 46) and UTCTime (clause 47)
in coordinated universal time with seconds: the only values the distinguished encoding rules
encode, since DER requires the final `Z` and the seconds element (X.690 §§11.7.1–11.7.2,
11.8.1–11.8.2). Local times, time differentials and omitted seconds are not represented.

Calendar dates are those of ISO 8601 (§3.7), whose Gregorian calendar extends backwards as the
proleptic Gregorian calendar (J.2.2). ISO 8601 itself is not modelled beyond the month lengths
and the leap second below.

Source: https://www.itu.int/rec/T-REC-X.680-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.680 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X680

/-- A leap year of the Gregorian calendar: divisible by 4, and not by 100 unless by 400 -/
def isLeapYear (year : Nat) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

/-- The number of days in month `month` (1 to 12) of `year` in the Gregorian calendar -/
def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 2 => if isLeapYear year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/--
A UTCTime value `YYMMDDhhmmssZ` (§47.3 a, b 2, c 1): the two low-order digits of the Christian
year, the month, the day of the month, the hour, the minutes and the seconds, in coordinated
universal time. The century is not part of the value.
-/
structure UTCTime where
  twoDigitYear : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr

/--
The fields are those of a UTCTime value (§47.3): `YY` below 100, `MM` 01 to 12, `DD` a day of
that month (01 to 31, and a calendar date, §47.2 a), `hh` 00 to 23, `mm` 00 to 59 and `ss` 00
to 59. February 29 is admitted when `YY` is divisible by 4, the years with those low-order digits
that include a leap year; the application that fixes the century decides the rest. With no hour
24, midnight is `000000` of the following day, as X.690 §11.8.3 requires.
-/
def UTCTime.Valid (time : UTCTime) : Prop :=
  time.twoDigitYear < 100 ∧ 1 ≤ time.month ∧ time.month ≤ 12 ∧ 1 ≤ time.day ∧
    time.day ≤ daysInMonth time.twoDigitYear time.month ∧ time.hour ≤ 23 ∧ time.minute ≤ 59 ∧
    time.second ≤ 59

instance (time : UTCTime) : Decidable time.Valid := by
  unfold UTCTime.Valid; infer_instance

/--
A GeneralizedTime value `YYYYMMDDhhmmss[.f…]Z` (§46.3 b with seconds): a calendar date with a
four-digit year (§46.3 a 1 NOTE 1), a UTC time of day to the second, and the decimal digits of
the fraction of a second, most significant first, `[]` for none (§46.3 a 2). Values whose
fractions differ only in trailing zeros have the same DER encoding (X.690 §11.7.3; §46.3 NOTE 3).
-/
structure GeneralizedTime where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  fraction : List Nat
  deriving DecidableEq, Repr

/--
The fields are those of a GeneralizedTime value: the year 0000 to 9999, a month 01 to 12 and a day
of that month in the Gregorian calendar, the hour 00 to 23 (§46.2 b excludes "midnight at the
end of a day", so midnight is `000000` of the following day, X.690 §11.7.5), the minute 00 to
59, the second 00 to 59 or 60 in the last minute of the UTC day (23:59:60, a positive leap
second of ISO 8601, §3.7), and decimal fraction digits. Which days have a leap second is
announced by the IERS and is not modelled, so 23:59:60 is admitted on every day.
-/
def GeneralizedTime.Valid (time : GeneralizedTime) : Prop :=
  time.year ≤ 9999 ∧ 1 ≤ time.month ∧ time.month ≤ 12 ∧ 1 ≤ time.day ∧
    time.day ≤ daysInMonth time.year time.month ∧ time.hour ≤ 23 ∧ time.minute ≤ 59 ∧
    (time.second ≤ 59 ∨ (time.hour = 23 ∧ time.minute = 59 ∧ time.second = 60)) ∧
    ∀ digit ∈ time.fraction, digit ≤ 9

instance (time : GeneralizedTime) : Decidable time.Valid := by
  unfold GeneralizedTime.Valid; infer_instance

end Standards.ITU.X680
