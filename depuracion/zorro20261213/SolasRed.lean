/- Restricciones de aislamiento por una segunda etiqueta de origen.
   Se cuentan como vértices distintos x e y aunque sus valores coincidan. -/
import RedHuellas
namespace SolasRed
open Salidas HuellaPrefijo RaicesGrafo

def SolaX (k L H : Nat) :=
  (∀ l, l<L → Cruce H (9*k+2) (9*l+2) → l=k) ∧
  (∀ l, l<L → ¬Cruce H (9*k+2) (81*l+20))

def SolaY (k L H : Nat) :=
  (∀ l, l<L → ¬Cruce H (81*k+20) (9*l+2)) ∧
  (∀ l, l<L → Cruce H (81*k+20) (81*l+20) → l=k)

theorem ocho {k L H : Nat} (p : SolaX k L H) (h : 3≤H) (r : k%8=7) :
    8*L≤9*k+1 := by
  let l := (9*k+1)/8
  have e : iterar 3 (9*k+2)=iterar 0 (9*l+2) := by
    change T (T (T (9*k+2)))=9*l+2
    unfold l T
    split <;> split <;> split <;> omega
  apply Nat.le_of_not_gt
  intro t
  have m := p.1 l (by unfold l; omega) (directos ⟨3,0,h,Nat.zero_le _,e⟩)
  unfold l at m
  omega

theorem tres {k L H : Nat} (p : SolaX k L H) (h : 2≤H) (g : k>0) (r : k%3=0) :
    3*L≤4*k := by
  let l := 4*k/3
  have e : iterar 0 (9*k+2)=iterar 2 (9*l+2) := by
    change 9*k+2=T (T (9*l+2))
    unfold l T
    split <;> split <;> omega
  apply Nat.le_of_not_gt
  intro t
  have m := p.1 l (by unfold l; omega) (directos ⟨0,2,Nat.zero_le _,h,e⟩)
  unfold l at m
  omega

theorem nueve {k L H : Nat} (p : SolaX k L H) (u : k<L) (h : 3≤H) :
    k%9≠2 ∧ k%9≠8 := by
  constructor
  · intro r
    apply p.2 (k/9) (by omega)
    exact directos ⟨0,0,Nat.zero_le _,Nat.zero_le _,show 9*k+2=81*(k/9)+20 by omega⟩
  intro r
  let l := (8*k-1)/9
  have e : iterar 0 (9*k+2)=iterar 3 (9*l+2) := by
    change 9*k+2=T (T (T (9*l+2)))
    unfold l T
    split <;> split <;> split <;> omega
  have m := p.1 l (by unfold l; omega) (directos ⟨0,3,Nat.zero_le _,h,e⟩)
  unfold l at m
  omega

theorem derecha {k L H i : Nat} (p : SolaY k L H) (t : i≤H) :
    9*L+2 ≤ 2*iterar i (81*k+20)+1 := by
  obtain ⟨b,h,u,v⟩ := HuellaPrefijo.anterior
    (RedHuellas.libre (k:=k) (x:=81*k+20) (Or.inr rfl) i)
  apply Nat.le_of_not_gt
  intro c
  apply p.1 (b/9) (by omega)
  rw [show 9*(b/9)+2=b by omega]
  exact ⟨b,⟨i,t,h⟩,0,Nat.zero_le _,base _⟩

theorem siete {k L H : Nat} (p : SolaX k L H) (u : k<L) (h : 4≤H) :
    k%27≠7 := by
  intro t
  let l := (16*k-4)/27
  have e : iterar 0 (9*k+2)=iterar 4 (81*l+20) := by
    change 9*k+2=T (T (T (T (81*l+20))))
    rw [show 81*l+20=48*k+8 by unfold l; omega,
        show T (48*k+8)=24*k+4 by unfold T; split <;> omega,
        show T (24*k+4)=12*k+2 by unfold T; split <;> omega,
        show T (12*k+2)=6*k+1 by unfold T; split <;> omega,
        show T (6*k+1)=9*k+2 by unfold T; split <;> omega]
  exact p.2 l (by unfold l; omega) (directos ⟨0,4,Nat.zero_le _,h,e⟩)

#print axioms siete

theorem quince {k L H : Nat} (p : SolaX k L H) (u : k<L) (h : 2≤H) :
    k%27≠15 := by
  intro t
  let l := (4*k-6)/27
  have e : iterar 0 (9*k+2)=iterar 2 (81*l+20) := by
    change 9*k+2=T (T (81*l+20))
    rw [show 81*l+20=12*k+2 by unfold l; omega,
        show T (12*k+2)=6*k+1 by unfold T; split <;> omega,
        show T (6*k+1)=9*k+2 by unfold T; split <;> omega]
  exact p.2 l (by unfold l; omega) (directos ⟨0,2,Nat.zero_le _,h,e⟩)

#print axioms quince

theorem cuarenta {k L H : Nat} (p : SolaX k L H) (u : k<L) (h : 5≤H) :
    k%81≠41 := by
  intro t
  let l := (32*k-16)/81
  have e : iterar 0 (9*k+2)=iterar 5 (81*l+20) := by
    change 9*k+2=T (T (T (T (T (81*l+20)))))
    rw [show 81*l+20=32*k+4 by unfold l; omega,
        show T (32*k+4)=16*k+2 by unfold T; split <;> omega,
        show T (16*k+2)=8*k+1 by unfold T; split <;> omega,
        show T (8*k+1)=12*k+2 by unfold T; split <;> omega,
        show T (12*k+2)=6*k+1 by unfold T; split <;> omega,
        show T (6*k+1)=9*k+2 by unfold T; split <;> omega]
  exact p.2 l (by unfold l; omega) (directos ⟨0,5,Nat.zero_le _,h,e⟩)

#print axioms cuarenta

#print axioms ocho
#print axioms tres
#print axioms nueve
#print axioms derecha
end SolasRed
