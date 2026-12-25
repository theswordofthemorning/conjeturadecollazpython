import CodexBGaoNucleo

/- Codex B · R2085 · Avocetas. En cada progresión se puede elegir otra en la que un intervalo de cualquier ancho prefijado se reúne a una hora común. -/
namespace CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion
open Salidas (iterar sumar)
open Finset Filter Topology
open CodexBGaoNucleo (Casillas toda cerca)
attribute [local irreducible] Salidas.iterar Salidas.T Reinicios.peso

theorem dos {s : ℕ} (p : 0<s) (x y : ℕ) :
    ∃a b K : ℕ,0<b ∧ ∀t : ℕ,
      iterar K (x+s*(a+b*t))=iterar K (y+s*(a+b*t)) := by
  obtain ⟨d,u,k,rfl,h,_⟩ := CodexBPasoCualquiera.descompone p
  obtain ⟨L,g⟩ := ((cerca h x u d y u d).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  have pos : (Casillas x (3^u*k) d y (3^u*k) d L).Nonempty := by
    by_contra f
    change 0<(#(Casillas x (3^u*k) d y (3^u*k) d L):ℝ)/2^L at g
    simp [not_nonempty_iff_eq_empty.mp f] at g
  obtain ⟨a,v⟩ := pos
  exact ⟨a,2^L,d+L,by positivity,toda v⟩

def Grupo (x L D : ℕ) := ∀i≤L,iterar D (x+i)=iterar D x

theorem grupo {s : ℕ} (p : 0<s) (x L : ℕ) :
    ∃a b D : ℕ,0<b ∧ ∀t : ℕ,Grupo (x+s*(a+b*t)) L D := by
  induction L with
  | zero => exact ⟨0,1,0,by decide,fun t i h=>by rw [show i=0 by omega,Nat.add_zero]⟩
  | succ L ih =>
    obtain ⟨a,b,D,pb,g⟩ := ih
    obtain ⟨u,v,K,pv,f⟩ := dos (Nat.mul_pos p pb) (x+s*a+(L+1)) (x+s*a)
    refine ⟨a+b*u,b*v,D+K,Nat.mul_pos pb pv,?_⟩
    intro t i hi
    rw [show a+b*u+b*v*t=a+b*(u+v*t) by ring]
    rcases Nat.eq_or_lt_of_le hi with rfl|q
    · rw [add_comm D K,sumar,sumar K D]
      have e := f t
      rw [show x+s*a+(L+1)+s*b*(u+v*t)=x+s*(a+b*(u+v*t))+(L+1) by ring,
        show x+s*a+s*b*(u+v*t)=x+s*(a+b*(u+v*t)) by ring] at e
      rw [e]
    · rw [sumar,sumar D K,g _ i (Nat.le_of_lt_succ q)]

end CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion
#print axioms CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion.dos
#print axioms CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion.grupo
