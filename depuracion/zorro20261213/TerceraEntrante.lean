/- Residuos necesarios tras la tercera bajada de pago desde d.
   Una eventual cuarta bajada desde un par siempre llega a un múltiplo de tres. -/
import CapasEntrantes
namespace TerceraEntrante
open VecinasPrefijo TerminalesHuella PesoFlechas FlechaDoble CapasEntrantes
variable {n t x y i j : Nat}

def Forma (x : Nat) := x%81=28 ∨ (x%9=3 ∧ x%2=1) ∨
  (x%27=18 ∧ x%2=1 ∧ x%8≠5) ∨ (x%27=25 ∧ x%2=1)

theorem forma (w : Segunda n x) : Forma x := by
  rcases w with a|⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega,b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,b,c⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega,b⟩))

def Tercera (y : Nat) := y%9=1 ∨ y%27=16 ∨
  (y%2=1 ∧ (y%81=34 ∨ y%81=54 ∨ y%27=9 ∨ y%27=12 ∨ y%9=4))

theorem porD (w : Forma x) (d : 4*y=3*x+1) : Tercera y := by
  rcases w with a|⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨by omega,Or.inl (by omega)⟩)
  exact Or.inl (by omega)

theorem porV (w : Forma x) (d : 2*y+1=x) (o : y%2=1) : Tercera y := by
  rcases w with a|⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩
  · exact Or.inr (Or.inr ⟨o,Or.inr (Or.inl (by omega))⟩)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr ⟨o,Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩)
  exact Or.inr (Or.inr ⟨o,Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩)

theorem tercera (h : I x i=(t,j)) (u : i<j) (w : Segunda n x) :
    ∃ y, Tercera y ∧ I y (i+1)=(t,j) := by
  obtain ⟨g,a⟩ := normal w
  have q := forma w
  clear w
  by_cases p : x%2=0
  · have b : x%81=28 := by unfold Forma at q; omega
    clear q
    rw [ip (by omega) a p,ir (b:=x/3) (by omega) (by omega)] at h
    exact ⟨_,Or.inr (Or.inr ⟨by omega,Or.inr (Or.inr (Or.inl (by omega)))⟩),h⟩
  by_cases d : x%4=1
  · rw [idoble (b:=(3*x+1)/4) g a d (by omega)] at h
    exact ⟨_,porD q (by omega),h⟩
  have v := (opciones g a h u).resolve_left d
  rw [im g a d v] at h
  exact ⟨_,porV q (by omega) (by omega),h⟩

theorem par (p : x%2=0) (w : Tercera x) (i : Nat) :
    ∃ y, 1<y ∧ y%3=0 ∧ I x i=I y (i+1) := by
  rcases w with b|b|⟨b,_⟩
  · rw [ip (by omega) (by omega) p,ir (b:=x/3) (by omega) (by omega)]
    exact ⟨_,by omega,by omega,rfl⟩
  · rw [ip (by omega) (by omega) p,ir (b:=x/3) (by omega) (by omega),
        ir (b:=(2*x-5)/9) (by omega) (by omega)]
    exact ⟨_,by omega,by omega,rfl⟩
  omega

end TerceraEntrante
#print axioms TerceraEntrante.forma
#print axioms TerceraEntrante.tercera
#print axioms TerceraEntrante.par
