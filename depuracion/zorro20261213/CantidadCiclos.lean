/- Los representantes pequeños se cuentan por su valor y los
   grandes reservan L puntos distintos de la unión de ciclos. -/
import PuntosCiclicos
namespace CantidadCiclos
open Salidas PalabrasExcursion CicloTecho PuntosCiclicos
variable {x y n N k L h q : Nat} {r : Nat → Nat}

theorem distintos (p : Acotado N x) (g : 4^L≤x) (i j : Nat) (a : i<j) (b : j<L) :
    iterar i x≠iterar j x := by
  intro e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
  rw [sumar] at e
  obtain ⟨l,u⟩ := p.1
  have v : Copa.Junta (iterar i x) x := ⟨0,i,rfl⟩
  obtain ⟨t,w⟩ := MaximoCiclo.recobrar u v
  have z : iterar d x=x := by
    conv => lhs; rw [← w,← sumar,Nat.add_comm t d,sumar,e.symm]
    exact w
  have o : 1<x := u.2.2 0
  have := PeriodoAltura.altura (by omega : 0<x) (by omega : 0<d) z
  have := Nat.pow_le_pow_right (by decide : 0<4) (show d≤L by omega)
  omega

theorem clasificar (r : Nat → Nat) (k N L : Nat)
    (u : ∀ i, i<k → Acotado N (r i))
    (v : ∀ i j, i<j → j<k → ¬Copa.Junta (r i) (r j)) :
    ∃ s t, k=s+t ∧
      Muchos s (fun x => x<4^L ∧ ∃ i, i<k ∧ x=r i) ∧
      Muchos (t*L) (fun x => Acotado N x ∧ ∃ i j, i<k ∧ x=iterar j (r i)) := by
  induction k with
  | zero => exact ⟨0,0,rfl,ninguno _,by rw [Nat.zero_mul]; exact ninguno _⟩
  | succ k ih =>
    obtain ⟨s,t,e,p,q⟩ := ih (fun i a => u i (by omega)) (fun i j a b => v i j a (by omega))
    by_cases g : r k<4^L
    · have b : Muchos 1 (fun x => x=r k) :=
        ⟨fun _ => r k,fun _ _ => rfl,fun _ _ i j _ => by omega⟩
      have w := unir p b (by
        rintro x ⟨_,i,c,d⟩ l
        exact v i k c (by omega) ⟨0,0,d.symm.trans l⟩)
      refine ⟨s+1,t,by omega,imagen (f:=id) w ?_ (fun _ _ _ _ y => y),
        imagen (f:=id) q ?_ (fun _ _ _ _ y => y)⟩
      · rintro x (⟨a,i,l,y⟩|rfl)
        · exact ⟨a,i,by omega,y⟩
        exact ⟨g,k,by omega,rfl⟩
      rintro x ⟨a,i,j,l,y⟩
      exact ⟨a,i,j,by omega,y⟩
    have o := u k (by omega)
    have b : Muchos L (fun x => ∃ i, x=iterar i (r k)) := by
      refine ⟨fun i => iterar i (r k),fun i _ => ⟨i,rfl⟩,?_⟩
      intro i j a d y
      rcases Nat.lt_trichotomy i j with l|l|l
      · exact False.elim (distintos o (by omega : 4^L≤r k) i j l d y)
      · exact l
      exact False.elim (distintos o (by omega : 4^L≤r k) j i l a y.symm)
    have w := unir q b (by
      rintro x ⟨_,i,j,c,d⟩ ⟨l,e⟩
      exact v i k c (by omega) ⟨j,l,d.symm.trans e⟩)
    refine ⟨s,t+1,by omega,imagen (f:=id) p ?_ (fun _ _ _ _ y => y),?_⟩
    · rintro x ⟨a,i,l,y⟩
      exact ⟨a,i,by omega,y⟩
    rw [Nat.succ_mul]
    apply imagen (f:=id) w _ (fun _ _ _ _ y => y)
    rintro x (⟨a,i,j,l,y⟩|⟨j,rfl⟩)
    · exact ⟨a,i,j,by omega,y⟩
    exact ⟨trasladar o j,k,j,by omega,rfl⟩

theorem cotaTotal (a : 3^q≤2^h) (b : 0<L) (k : Nat) (r : Nat → Nat)
    (u : ∀ i, i<k → Acotado (2^h) (r i))
    (v : ∀ i j, i<j → j<k → ¬Copa.Junta (r i) (r j)) : k≤4^L+cota h q/L := by
  obtain ⟨s,t,e,p,w⟩ := clasificar r k _ L u v
  have g := contar p (N:=4^L) (fun _ y => y.1)
  have z : Muchos (t*L) (Acotado (2^h)) := imagen (f:=id) w (fun _ y => y.1) (fun _ _ _ _ y => y)
  have := (Nat.le_div_iff_mul_le b).mpr (puntos a z)
  omega

end CantidadCiclos
#print axioms CantidadCiclos.distintos
#print axioms CantidadCiclos.clasificar
#print axioms CantidadCiclos.cotaTotal
