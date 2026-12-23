import CodexBDosSubidasUnaBajada

/- Codex B · Las dos subfamilias del ejemplo coexisten con
   subidas iniciales ilimitadas. Sus relojes se leen exactamente. -/
namespace CodexBDosPadresEnAscenso
open Salidas (iterar T)
open CodexBDosSubidasUnaBajada (Par subidas juntos)
open CodexBPrimerAscenso (Pico Alto)
open CodexBCartografia (anota)
open CodexBEncuentroDieciseis (viajero)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x c j m : ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def Padres (x : ℕ) := ∃ t,
    x=65535+589824*(7+73*(64*t)) ∧ x/2=327679+589824*(3+73*(32*t))
def D (j : ℕ) := 22+18*j
def X (j : ℕ) := 2^D j-1

theorem clase (p : x+1=4194304*c) (g : c ≡ 1 [MOD 657]) : Padres x := by
  rw [Nat.ModEq] at g
  exact ⟨c/657,by omega,by omega⟩

theorem viajan (p : Padres x) : viajero x ∧ viajero (x/2) := by
  obtain ⟨u,a,b⟩ := p
  unfold viajero
  rw [b,a,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  decide +kernel

theorem alza (j : ℕ) : X j+1=2^D j := by
  unfold X;have : 0<2^D j := by positivity
  omega

theorem restos (j : ℕ) : Padres (X j) := by
  have e := alza j
  unfold D at e
  rw [pow_add,show 2^22=4194304 by decide] at e
  apply clase e
  rw [pow_mul]
  simpa using (show 2^18 ≡ 1 [MOD 657] by decide).pow j

theorem par (j : ℕ) : Par (X j) (D j) := by
  have e : X j+1=2^D j*1 := by rw [alza,mul_one]
  refine ⟨by unfold D;omega,⟨1,e⟩,?_⟩
  have p := ImparesSocio.racha e
  rw [mul_one] at p
  have u : 3^D j ≡ 1 [MOD 4] := by
    rw [show D j=2*(11+9*j) by unfold D;omega,pow_mul]
    simpa using (show 3^2 ≡ 1 [MOD 4] by decide).pow (11+9*j)
  rw [Nat.ModEq] at u
  omega

theorem exacto (j : ℕ) :
    Padres (X j) ∧ Pico (X j) (D j) ∧ Pico (X j/2) (D j-1) ∧
    anota (X j) (D j+2) (X j/2) (D j+1) (1,0) ∧
    4*iterar (D j+2) (X j)+1=3^D j := by
  obtain ⟨f,g⟩ := subidas (par j)
  refine ⟨restos j,f,g,juntos (par j),?_⟩
  have t := ImparesSocio.racha (show X j+1=2^D j*1 by rw [alza,mul_one])
  have v := (par j).cima
  rw [Salidas.sumar]
  simp only [iterar,T]
  split_ifs <;> omega

theorem sin_limite (N : ℕ) : ∃ x, Padres x ∧ Alto x N ∧ Alto (x/2) N := by
  obtain ⟨u,v⟩ := CodexBDosSubidasUnaBajada.antes (par N)
  exact ⟨_,restos N,fun i a b=>u _ a (by unfold D;omega),
    fun i a b=>v _ a (by unfold D;omega)⟩

theorem ejemplo : X 0=4194303 ∧ X 0/2=2097151 ∧
    iterar 24 (X 0)=7845264902 ∧ iterar 23 (X 0/2)=7845264902 := by decide +kernel

end CodexBDosPadresEnAscenso
#print axioms CodexBDosPadresEnAscenso.clase
#print axioms CodexBDosPadresEnAscenso.viajan
#print axioms CodexBDosPadresEnAscenso.alza
#print axioms CodexBDosPadresEnAscenso.restos
#print axioms CodexBDosPadresEnAscenso.par
#print axioms CodexBDosPadresEnAscenso.exacto
#print axioms CodexBDosPadresEnAscenso.sin_limite
#print axioms CodexBDosPadresEnAscenso.ejemplo
