import CodexBCopiasSeparadas
import CodexBFormulaDeCita
import CodexBTrazo

/- Codex B · Se puede prescribir el peso adicional de una prolongación
   binaria cualquiera. Cinco fechas bastan para llevar a todos los
   padres a la fecha 21 con peso 16. -/
namespace CodexBCincoFechasDeAjuste
open Salidas (iterar)
open Reinicios (alzar peso)
open CodexBEncuentroDieciseis (viajero en)
open CodexBCopiaSimultanea (D Q A alza cabecera)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {a b h j s P u : ℕ}
set_option maxHeartbeats 1200000

theorem cambia (a b h u j : ℕ) :
    iterar (D b+j) (alza a b h (u+2^j))%2 ≠ iterar (D b+j) (alza a b h u)%2 ∧
    peso (D b+j) (alza a b h (u+2^j))=peso (D b+j) (alza a b h u) := by
  have e : alza a b h (u+2^j)=alza a b h u+2^(D b+j)*3^(h+2) := by
    unfold alza D
    rw [pow_add,pow_add,pow_add];ring
  rw [e,(alzar _ _ _).1,(alzar _ _ _).2,←pow_add]
  have v (m : ℕ) : 3^m%2=1 := by rw [Nat.pow_mod];simp
  rw [Nat.add_mod,v]
  exact ⟨by omega,rfl⟩

theorem prolonga (a b h : ℕ) (l : s≤j) :
    ∃ u<2^j, peso (D b+j) (alza a b h u)=peso (D b) a+s := by
  induction j generalizing s with
  | zero =>
    rw [show s=0 by omega]
    exact ⟨0,by decide,(cabecera _ _ _ _).2⟩
  | succ j ih =>
    obtain ⟨t,r,f⟩ := ih (s:=min s j) (by omega)
    obtain ⟨m,n⟩ := cambia a b h t j
    rw [pow_succ,←Nat.add_assoc]
    by_cases k : iterar (D b+j) (alza a b h t)%2=s-min s j
    · refine ⟨t,by omega,?_⟩
      rw [Cota.sumaPeso,peso,peso,f,k];omega
    refine ⟨t+2^j,by omega,?_⟩
    rw [Cota.sumaPeso,peso,peso,n,f]
    omega

theorem minimo (p : viajero a) (b : ℕ) : 11≤peso (D b) a := by
  have l := CodexBFormulaDeCita.alto (en p).1
  have e : a%589824+2^16*(9*(a/589824))=a := by
    rw [←mul_assoc];exact Nat.mod_add_div _ _
  have t := (alzar 16 (a%589824) (9*(a/589824))).2
  rw [e] at t
  unfold D
  rw [Cota.sumaPeso,t]
  omega

def reducido (a b h : ℕ) := a<589824*(2^b*3^h)
def ajuste (a b h j P u : ℕ) :=
    u<2^j ∧ peso (D (b+j)) (alza a b h u)=P

theorem prepara (p : viajero a) (h : ℕ) (m : D b≤P) (l : P≤11+j) :
    ∃ u, ajuste a b h j P u := by
  have v := minimo p b
  have y := CodexBTrazo.cota (D b) a
  obtain ⟨t,r,f⟩ := prolonga a b h (show P-peso (D b) a≤j by omega)
  rw [Nat.add_sub_of_le (y.trans m)] at f
  exact ⟨t,r,by rw [show D (b+j)=D b+j by unfold D;omega,f]⟩

theorem baja (p : viajero a) (r : reducido a b h) (l : u<2^j) :
    viajero (alza a b h u) ∧ reducido (alza a b h u) (b+j) h := by
  constructor
  · unfold alza viajero;rw [Nat.add_mul_mod_self_left];exact p
  unfold reducido alza at *
  have k := Nat.mul_le_mul_left (589824*(2^b*3^h)) l
  rw [Nat.mul_succ] at k
  rw [show 589824*(2^(b+j)*3^h)=589824*(2^b*3^h)*2^j by rw [pow_add];ring,
      ←mul_assoc 589824]
  omega

theorem cinco (p : viajero a) : ∃ u<32, peso 21 (a+589824*u)=16 := by
  obtain ⟨u,k,t⟩ := prepara p 0 (j:=5) (P:=16) (b:=0) (by decide) (by decide)
  exact ⟨u,k,by simpa [alza,D] using t⟩

end CodexBCincoFechasDeAjuste
#print axioms CodexBCincoFechasDeAjuste.cambia
#print axioms CodexBCincoFechasDeAjuste.prolonga
#print axioms CodexBCincoFechasDeAjuste.minimo
#print axioms CodexBCincoFechasDeAjuste.prepara
#print axioms CodexBCincoFechasDeAjuste.baja
#print axioms CodexBCincoFechasDeAjuste.cinco
