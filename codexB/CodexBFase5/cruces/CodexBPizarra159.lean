import CodexBPosicionDeVuelta
import CodexBRecobraOrigen

/- Codex B · Ejemplo cerrado con el padre 159. Las igualdades
   del índice y la visita de las dos subfamilias son exactas. -/
namespace CodexBPizarra159
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBNudoDeV
open CodexBFichaCorta CodexBListaCorta CodexBListaRepetida CodexBUnionCorta
open CodexBUltimoBrazo CodexBPrimeraV CodexBFactorDeVuelta CodexBCuentaDeVueltas
open CodexBRecobraOrigen CodexBBandaCorta
set_option maxRecDepth 36000
set_option maxHeartbeats 25000000

def f := fija.elige 159 159
def u := 140291834
def v := 202476721
def x := 82747490697375
def y := 119425629487263

theorem padre : Padre 159 := by unfold Padre;decide +kernel
theorem inicio159 : En 159 x := ⟨padre,by decide⟩
theorem final : En 159 y := ⟨padre,by decide⟩

theorem nudo : CodexBNudoCorto.Nudo 159 159 x y := by
  refine ⟨inicio159,final,⟨iterar 16 x/4096,?_⟩,?_⟩ <;> decide +kernel

theorem anchos : f.bits=28 ∧ f.tritos=18 := by decide +kernel

attribute [local irreducible] QuinceMenos.pendientes f
theorem camino_fijo : Cadena 159 159 f := by rw [f];exact base (fija.correcta padre padre)

theorem casillas : Exacta 159 159 f u v := by
  obtain ⟨a,b,h⟩ := CodexBUnionCorta.exacta camino_fijo
  have p : f.relacion (P 159 u) (P 159 v) := by rw [f];exact nudo
  obtain ⟨n,g,t⟩ := (h.2.2 _ _).mp p
  have j : u<2^f.bits := by rw [anchos.1];decide
  have l : u=a := by rw [←Nat.mod_eq_of_lt j,g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.1]
  have k : v<3^f.tritos := by rw [anchos.2];decide
  have m : v=b := by rw [←Nat.mod_eq_of_lt k,t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.2.1]
  rwa [l,m]

theorem entera (i j : ℕ) : CodexBNudoCorto.Nudo 159 159 (P 159 i) (P 159 j) ↔
    ∃ n, i=u+2^28*n ∧ j=v+3^18*n := by
  have h := casillas.2.2 i j
  rw [anchos.1,anchos.2,f] at h
  exact h

theorem factor (t : ℕ) : indice f u v t=118985033*t+32950 := by
  rw [indice,anchos.1,anchos.2,CodexBIndiceDeVuelta.L]
  rfl

theorem pareja : Factores (2^28) (3^18) (indice f u v u) 1 0 62184887 ∧
    Factores (2^28) (3^18) (indice f u v v) 0 1 62184887 := by
  rw [factor,factor]
  constructor <;> constructor <;> decide +kernel

theorem primera : Par (V y) x y 46 0 ∧ lectura 28 18 (V y)=82747490697377 := by
  have p : f.relacion x y := by rw [f];exact nudo
  have h := (encuentro camino_fijo p).1
  rw [anchos.1,anchos.2] at h
  exact ⟨h,by decide +kernel⟩

end CodexBPizarra159
#print axioms CodexBPizarra159.entera
#print axioms CodexBPizarra159.factor
#print axioms CodexBPizarra159.pareja
#print axioms CodexBPizarra159.primera
