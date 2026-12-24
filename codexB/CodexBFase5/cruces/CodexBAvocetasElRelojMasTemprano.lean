import CodexBAvocetasUnSoloEmparejamientoLocal

/- Codex B · R777 · Avocetas. Se prolonga cada cita hasta un extremo y se retira un paso común, salvo cuando ya se usa la fecha cero. -/
namespace CodexBAvocetasElRelojMasTemprano
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
attribute [local irreducible] Salidas.T Reinicios.peso

def Temprana (n : ℕ) (F : ℕ → ℕ) := ∃ p q r s, Cuatro p q r s ∧
  iterar n (F p)=F q ∧ Par n F r s

def avanza (j : ℕ) (F : ℕ → ℕ) (p : ℕ) := iterar j (F p)
def Borde (n : ℕ) (F : ℕ → ℕ) (p q : ℕ) :=
  iterar n (F p)=F q ∨ iterar n (F q)=F p

variable {F : ℕ → ℕ} {n p q r s : ℕ}

theorem una (a : Par (n+1) F p q) : Borde (n+1) F p q ∨ Par n (avanza 1 F) p q := by
  unfold Par at a
  rw [puntas] at a
  rcases a with ⟨_|i,l,e⟩|⟨_|j,l,e⟩
  · exact Or.inl (Or.inr e.symm)
  · rw [iterar,iterar] at e
    exact Or.inr ⟨i,by omega,n,le_rfl,e⟩
  · exact Or.inl (Or.inl e.symm)
  rw [iterar,iterar] at e
  exact Or.inr ⟨n,le_rfl,j,by omega,e.symm⟩

theorem juntas (a : Par (n+1) F p q) (b : Par (n+1) F r s)
    (u : Cuatro p q r s) (v : Cuatro q p r s) (w : Cuatro r s p q) (z : Cuatro s r p q) :
    Temprana (n+1) F ∨ (Par n (avanza 1 F) p q ∧ Par n (avanza 1 F) r s) := by
  rcases una a with (f|f)|f
  · exact Or.inl ⟨_,_,_,_,u,f,b⟩
  · exact Or.inl ⟨_,_,_,_,v,f,b⟩
  rcases una b with (h|h)|h
  · exact Or.inl ⟨_,_,_,_,w,h,a⟩
  · exact Or.inl ⟨_,_,_,_,z,h,a⟩
  exact Or.inr ⟨f,h⟩

theorem paso (h : Dos (n+1) F) : Temprana (n+1) F ∨ Dos n (avanza 1 F) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact (juntas a b (by unfold Cuatro;decide) (by unfold Cuatro;decide)
      (by unfold Cuatro;decide) (by unfold Cuatro;decide)).imp_right Or.inl
  · exact (juntas a b (by unfold Cuatro;decide) (by unfold Cuatro;decide)
      (by unfold Cuatro;decide) (by unfold Cuatro;decide)).imp_right (fun z=>Or.inr (Or.inl z))
  exact (juntas a b (by unfold Cuatro;decide) (by unfold Cuatro;decide)
    (by unfold Cuatro;decide) (by unfold Cuatro;decide)).imp_right (fun z=>Or.inr (Or.inr z))

end CodexBAvocetasElRelojMasTemprano
#print axioms CodexBAvocetasElRelojMasTemprano.una
#print axioms CodexBAvocetasElRelojMasTemprano.juntas
#print axioms CodexBAvocetasElRelojMasTemprano.paso
