import Init

namespace VicunasRampaLarga

abbrev Estado := Nat × Nat

def paso (p : Estado) : Estado :=
  if p.1 % 2 == 0 then (p.1 / 2, p.2) else ((3*p.1+1)/2, p.2+1)

/-- Comprueba todos los sitios con sus pesos, el primer descenso y la forma de la rampa. -/
def perfil (m t j : Nat) (extras : List Nat) : Nat → Nat → Estado → Estado → Estado → Estado → Estado → Bool
  | 0, _, x, _, _, _, _ => x.1 < m
  | n+1, h, x, a, b, c, d =>
    x.1 >= m && (x.1%2 == (if h<t || h==t+1 || extras.contains h then 1 else 0))
      && x != a && x != b && x != c && ((x == d) == (h >= j))
      && perfil m t j extras n (h+1) (paso x) (paso a) (paso b) (paso c) (paso d)

def rampaVarios (t j d u : Nat) (extras : List Nat) : Bool :=
  let m := 2^t*u-1
  perfil m t j extras d 0 (m,0) (m-1,0) (m-2,0) (m-3,0) (m-4,0)

def rampa (t j d u : Nat) (extra : Option Nat := none) : Bool :=
  rampaVarios t j d u extra.toList

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rampa_dieciocho : rampa 18 30 31 20563 = true := by decide +kernel
theorem rampa_diecinueve : rampa 19 31 32 17777 = true := by decide +kernel
theorem rampa_ciento_cincuenta :
    rampa 150 230 240 6347334062476038230068196195 = true := by decide +kernel

end VicunasRampaLarga

#print axioms VicunasRampaLarga.rampa_dieciocho
#print axioms VicunasRampaLarga.rampa_diecinueve
#print axioms VicunasRampaLarga.rampa_ciento_cincuenta
