import VicunasMenores

namespace ReentradasUnaOrbita

/-- Fase 3^ceil(log₃(2^i))/2^i, enumerada sin logaritmos. -/
def fase : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | i+1 =>
    let (a,d) := fase i
    (if a < 2*d then 3*a else a, 2*d)

def letras : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | n+1, a, d =>
    if 2*a ≥ 3*d then true :: letras n (2*a) (3*d)
    else false :: letras n (2*a) d

/-- Al contraer el radio, se toman las dos continuaciones de cada nivel interior. -/
def vecinos (subeReferencia : Bool) : List ℕ → List ℕ
  | x::y::z::resto =>
    (if subeReferencia then x+y else y+z) :: vecinos subeReferencia (y::z::resto)
  | _ => []

def retroceder (datos : ℕ × List ℕ) (b : Bool) : ℕ × List ℕ :=
  let (radio, v) := datos
  let v' := v.mapIdx fun i n => if i=radio then 5*n else n
  (radio-1, vecinos b v')

def norma (m i : ℕ) : ℕ :=
  let (a,d) := fase i
  let palabra := letras m a d
  let v := (palabra.reverse.foldl retroceder (2*m, List.replicate (4*m+1) 1)).2
  v.foldl max 0

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem certificado_18 :
    ((List.range 19).map (norma 18)).foldl max 0 = 50419217803648 := by
  decide +kernel

theorem octavo : (50419217803648:ℕ)^8 < 2^72 * 5^126 := by decide +kernel

/-- H₂(0,11) < 1/2 multiplicando por 100 y exponenciando. -/
theorem once_por_ciento : (100:ℕ)^100 < 2^50 * 11^11 * 89^89 := by decide +kernel

/-- d=2/5, r=1/70: cota de codificación inversa con u=1/40.
El exponente de (40/39) es 41/70. -/
theorem un_retorno : (2:ℕ)^28 * 40^42 < 2^35 * 39^41 := by decide +kernel

end ReentradasUnaOrbita

#print axioms ReentradasUnaOrbita.certificado_18
#print axioms ReentradasUnaOrbita.octavo
#print axioms ReentradasUnaOrbita.once_por_ciento
#print axioms ReentradasUnaOrbita.un_retorno
