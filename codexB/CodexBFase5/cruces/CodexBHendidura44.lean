import CodexBRetrocesoDeUnaClase

/- Codex B · Una subfamilia entera del padre 156507. Cada índice
   determina una componente distinta de la red de 44. Una parte
   infinita está, sin embargo, en la misma componente de 45 que 27. -/
namespace CodexBHendidura44
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBArranque (P)
open CodexBEncuentroDieciseis (viajero)
open CodexBCorteDeLaRed (libre)
open CodexBVentanaPorCortes (visto contiene desde_grupo aumenta)
open CodexBRedPorPrimerCorte (salida)
open CodexBRetrocesoDeUnaClase (permanece libre_iff)
open CodexBFiltroCuarentaYCuatro (z)
open CodexBFallaCuarentaYCuatro (x llega convergen)
open CodexBRedDePlazo (grupo)
open IgualdadIdentitaria (Identicos)
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

def rama (n : ℕ) := P 156507 (3204017810 + 2^44*3^29*n)
def fin (n : ℕ) := z + 3^43*589824*n

theorem peso44 : peso 44 x=14 := by decide +kernel
theorem peso219 : peso 219 x=106 := by decide +kernel
theorem base27 : viajero 27 := by unfold viajero;decide +kernel
theorem corte27 : iterar 70 27=1 := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {m n D : ℕ}

theorem viaja (n : ℕ) : viajero (rama n) := by
  have p := CodexBFallaCuarentaYCuatro.p
  rw [viajero,rama,P,Nat.add_mul_mod_self_left]
  unfold viajero at p
  exact p

theorem punto (n : ℕ) : iterar 44 (rama n)=fin n := by
  have g := (alzar 44 x (2^16*3^31*n)).1
  rw [llega,peso44] at g
  rw [show rama n=x+2^44*(2^16*3^31*n) by unfold rama P x;ring,g,fin]
  ring

theorem corte (n : ℕ) : libre 44 (fin n) := by
  apply permanece CodexBPuntoCuarentaYCuatro.no_antes (le_refl 44)
  exact Nat.add_mul_mod_self_left _ _ _

theorem parada (n : ℕ) : salida (visto 44) (rama n) (fin n) :=
  ⟨⟨44,contiene (viaja n) le_rfl,punto n⟩,libre_iff.mp (corte n)⟩

theorem separa (l : D≤44) : grupo D (rama m) (rama n) ↔ m=n := by
  constructor
  · intro h
    have a := desde_grupo (aumenta l h)
    have f := (CodexBRedPorPrimerCorte.grupo (parada m)).mp a
    have e := CodexBRedPorPrimerCorte.unica f (parada n)
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3^43*589824) (Nat.add_left_cancel e)
  rintro rfl
  exact .refl _

theorem levanta (n : ℕ) : iterar 219 (rama (2^159*n))=1+3^137*n := by
  have g := (alzar 219 x (3^31*n)).1
  rw [convergen.1,peso219] at g
  rw [show rama (2^159*n)=x+2^219*(3^31*n) by unfold rama P x;ring,g]
  ring

theorem potencia (d : ℕ) : iterar d (2^d)=1 := by
  induction d with
  | zero => rw [iterar,pow_zero]
  | succ d ih =>
    rw [iterar,pow_succ',show T (2*2^d)=2^d by rw [T,ite_eq_left (by omega)];omega]
    exact ih

theorem escala (q : ℕ) (l : 1<q) (h : Nat.Coprime 2 q) (N : ℕ) :
    ∃ n>N, ∃ d, 1+q*n=2^d := by
  let e := q.totient
  let k := (N+1)*q
  have u : 0<e := Nat.totient_pos.mpr (by omega)
  have f : 2^(e*k) ≡ 1 [MOD q] := by
    rw [pow_mul,←one_pow k (M:=ℕ)]
    exact (Nat.ModEq.pow_totient h).pow k
  have a : 2^(e*k)%q=1 := Eq.trans f (Nat.mod_eq_of_lt l)
  have b := Nat.mod_add_div (2^(e*k)) q
  rw [a] at b
  refine ⟨2^(e*k)/q,?_,e*k,b⟩
  have g := Nat.lt_two_pow_self (n:=e*k)
  have v : k≤ e*k := by simpa using Nat.mul_le_mul_right k u
  exact le_of_not_gt fun t=>(Nat.not_le_of_lt (v.trans_lt g))
    ((Nat.div_lt_iff_lt_mul (by omega : 0<q)).mp t).le

theorem infinitos (N : ℕ) : ∃ n>N, grupo 45 (rama n) 27 := by
  obtain ⟨m,l,d,e⟩ := escala (3^137) (by decide) ((by decide : Nat.Coprime 2 3).pow_right _) N
  refine ⟨2^159*m,?_,(CodexBUmbralExacto.identidad (viaja _) base27).mpr ?_⟩
  · exact l.trans_le (by simpa using Nat.mul_le_mul_right m (by decide : 1≤2^159))
  exact (CodexBIdentidad.shortcut _ _).mpr ⟨219+d,70,by rw [sumar,levanta,e,potencia,corte27]⟩

end CodexBHendidura44
#print axioms CodexBHendidura44.separa
#print axioms CodexBHendidura44.infinitos
