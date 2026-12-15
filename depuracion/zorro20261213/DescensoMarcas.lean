/- Tritonas. Se reserva P para las entradas de la inducción ponderada.
   En las preguntas restantes puede bastar el descenso desde n. -/
import Treinta
namespace TresMarcas.Treinta
open IgualdadIdentitaria Salidas QuinceMenos Intercambios Orden

def Imagen (z : Nat) :=
  ∃ x y, Filas x y ∧ 3 ∣ x+1 ∧ Mueve y z

theorem continua {x z : Nat} (h : Imagen z) (m : Mueve z x) : Imagen x := by
  obtain ⟨u,y,f,d,i,b,p,q⟩ := h
  obtain ⟨j,a,e,g⟩ := m
  rw [q] at e
  have cop : (2^j).Coprime (3^i) :=
    ((by decide : Nat.Coprime 2 3).pow_left j).pow_right i
  obtain ⟨c,t⟩ := cop.dvd_of_dvd_mul_left (show 2^j ∣ 3^i*b from ⟨a,e⟩)
  rw [t,Nat.mul_left_comm] at e
  have w := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<2)) e
  refine ⟨u,y,f,d,i+j,c,?_,?_⟩
  · rw [p,t,Nat.pow_add,Nat.mul_assoc]
  rw [g,←w,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^j)]

def Persiste (D x : Nat) :=
  ∃ k a, x+1=3^k*a ∧ a%3≠0 ∧
    ∀ i≤D, 2^(k+1)*a ≤ iterar i (3*x+2)+1

def Seleccion (D x : Nat) :=
  Queda Filas costes x ∧ (Imagen x ∨ Persiste D x)

theorem internas {D : Nat}
    (h : ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Seleccion D x → P x)
    {x : Nat} (dv : 3 ∣ x+1) (fila : ∃ y, Filas x y) : P x := by
  have sube : ∀ k z a, costes a*(z+1)=k → 0<z → Entrada z → admite a z → Imagen z → P z := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro z a hk hz he ha im
      obtain ⟨j,q,u,az,au,hu,par,d,_,e⟩ := salida hz he
      apply e.mpr
      by_cases f : u%4=2
      · exact Intercambios.fusion f
      apply Classical.byContradiction
      intro np
      apply np
      refine h u hu (by omega) d ⟨?_,Or.inl (continua im ⟨j,q,az,au⟩)⟩
      intro y hf
      have eq := (llega hf d).1
      refine ⟨fun p => np (eq.mpr (por_fusion p)),z,a,hz,he,ha,⟨j,q,az,au⟩,?_⟩
      intro w b hw ew hb m
      rw [hk]
      exact Nat.le_of_not_gt (fun lt => np (eq.mpr ((transporta m).mpr
        (ih _ lt w b rfl hw ew hb ⟨u,y,hf,d,m⟩))))
  obtain ⟨y,hf⟩ := fila
  obtain ⟨e,w,a,hw,ew,ha,m,q⟩ := llegaMoviendo hf dv
  exact e.mpr (q.mpr (sube _ w a rfl hw ew ha ⟨x,y,hf,dv,m⟩))

theorem positivo (i x : Nat) (h : 0<x) : 0<iterar i x := by
  induction i generalizing x with
  | zero => exact h
  | succ i ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

theorem descenso (D : Nat) :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Seleccion D x → P x := by
  constructor
  · intro g x hx _ _ _
    exact identicos_trans ((llega_a_1_iff _).mp (g x hx))
      (identicos_symm ((llega_a_1_iff _).mp (g (3*x+2) (by omega))))
  intro h
  apply collatz_iff_ley_en_3_y_7.mpr
  intro n hn hc
  let z := n/2
  have hz : 0<z := by unfold z; omega
  obtain ⟨s,q,x,az,_,ax,hx,par,eq⟩ := par_siguiente hz
  have q3 : q%3≠0 := by
    intro e
    obtain ⟨t,r⟩ := Nat.dvd_of_mod_eq_zero e
    rw [r,Nat.mul_left_comm] at az
    unfold z at az
    omega
  have dv : 3 ∣ x+1 := by
    cases s with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at az ax; unfold z at az; omega
    | succ i => rw [ax,Nat.pow_succ',Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have b := adelante 1 n
  rw [iterar,iterar,Salidas.paso (3*z+2) (by unfold z; omega)] at b
  by_cases g : P x
  · exact ⟨z,hz,by unfold z; omega,identicos_trans b (identicos_symm (eq.mpr g))⟩
  have hp : x%4=0 := by
    have r : x%4≠2 := fun v => g (Intercambios.fusion v)
    omega
  have fuera : ¬∃ y, Filas x y := fun f => g (internas h dv f)
  have e : n+1=2^(s+1)*q := by rw [Nat.pow_succ',Nat.mul_assoc,←az]; unfold z; omega
  have u := repetir vuelta1 (s+1) n q e
  rw [Nat.one_mul,Nat.pow_succ',Nat.mul_assoc,←ax] at u
  have nx := adelante (s+1) n
  rw [show iterar (s+1) n=3*x+2 by omega] at nx
  apply Classical.byContradiction
  intro neg
  apply g
  refine h x hx hp dv ⟨fun y hf => (fuera ⟨y,hf⟩).elim,Or.inr ⟨s,q,ax,q3,?_⟩⟩
  intro i _
  apply Nat.le_of_not_gt
  intro l
  exact neg ⟨_,positivo i (3*x+2) (by omega),by omega,identicos_trans nx (adelante i _)⟩

#print axioms continua
#print axioms internas
#print axioms descenso
end TresMarcas.Treinta
