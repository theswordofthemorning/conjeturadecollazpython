/- Cobertura de los filtros previos a la exploración de ocho enlaces.
   La hipótesis finita del último teorema queda separada del cálculo. -/
import OchoEnlace
import RangoOcho
namespace PlanOcho
open Salidas TresUnos FranjaEnlace EnlaceInterior NueveEnlace RangoOcho

inductive Nivel (h : Nat) : Nat → Nat → Nat → Prop
  | cero : Nivel h 0 0 0
  | agregar {d t r j q : Nat} (p : Nivel h d t r)
      (l : 6*h/5+4≤j) (a : 3^q<2^j) (b : 2^j<2*3^q)
      (u : t+j≤400) (v : 2^(t+j)<2*3^(r+q)) : Nivel h (d+1) (t+j) (r+q)

theorem superior {h d t r : Nat} (n : Nivel h d t r) : 3^r≤2^t := by
  induction n with
  | cero => exact Nat.le_refl _
  | agregar _ _ a _ _ _ ih =>
    rw [Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul ih (Nat.le_of_lt a)

theorem quitar {i w t r : Nat} (a : 3^w≤2^i)
    (b : 2^(t+i)<2*3^(r+w)) : 2^t<2*3^r := by
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc] at b
  exact Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le b (Nat.mul_le_mul_left _ a))

theorem nivelReal {h k a e m b f : Nat} {L : List Nat} (v : 20≤h)
    (r : Lista h k a e m b f L) (u : L.sum≤400) :
    ∃ R, Nivel h L.length L.sum R ∧ peso L.sum a+e=R+f := by
  have base : 1048576≤2^h := Nat.pow_le_pow_right (by decide : 0<2) v
  induction r with
  | fin => exact ⟨0,.cero,by simp [peso]⟩
  | @paso k a e m b f t c g i L x s t1 p d r ih =>
    obtain ⟨y,z,l,l1,_,_,final,_⟩ := extremos r
    rw [Nat.pow_succ'] at t1
    rw [List.sum_cons] at u ⊢
    obtain ⟨q,A,B,C⟩ := rigido x y base (by omega) s t1 p (by omega)
    obtain ⟨w,N,E⟩ := ih (by omega)
    obtain ⟨R,P,Q,_⟩ := rigido x z base l (by omega) t1
      (show iterar (i+L.sum) a=c by rw [sumar,p,final]) u
    rw [EntradaDirecta.sumarPeso,p] at P ⊢
    rw [Nat.add_comm i L.sum,show R=w+q by omega] at Q
    refine ⟨w+q,?_,by omega⟩
    rw [List.length_cons,Nat.add_comm i L.sum]
    exact .agregar N d C B (by omega) Q

def Opcion (h d t k j : Nat) : Prop :=
  ∃ r q u w, Nivel h d t r ∧ 6*h/5+4≤j ∧ 3^q<2^j ∧ 2^j<2*3^q ∧
    Nivel h (7-d) u w ∧ t+j+u≤400 ∧ 2^(t+j+u)<2*3^(r+q+w) ∧
    2^h≤k ∧ umbral h (j+u) (q+w)≤k

-- F puede incluir más opciones al tomar un solo umbral para toda una fila.
abbrev Filtro := Nat → Nat → Nat → Nat → Nat → Prop
inductive Busca (F : Filtro) (h : Nat) : Nat → Nat → Nat → Nat → Prop
  | fin {t k a : Nat} : Busca F h 8 t k a
  | paso {d t k a i m b f : Nat} (o : F h d t k i) (l : 2^h≤m)
      (s : m<k) (y : Lado m b f) (p : iterar i a=b)
      (resto : Busca F h (d+1) (t+i) m b) : Busca F h d t k a

theorem cubrir {F : Filtro} (acepta : ∀ h d t k j, Opcion h d t k j → F h d t k j)
    {h k a e m b f : Nat} {L : List Nat} (v : 20≤h)
    (r : Lista h k a e m b f L) {d t R : Nat} (n : Nivel h d t R)
    (l : d+L.length=8) (u : t+L.sum≤400)
    (w : ∃ V, peso L.sum a+e=V+f ∧ 2^(t+L.sum)<2*3^(R+V)) :
    Busca F h d t k a := by
  have base : 1048576≤2^h := Nat.pow_le_pow_right (by decide : 0<2) v
  induction r generalizing d t R with
  | fin =>
    rw [show d=8 by simpa using l]
    exact .fin
  | @paso k a e m b f z c g i L x s t1 p dur r ih =>
    obtain ⟨y,final,ini,ini1,_,_,pasos,_⟩ := extremos r
    rw [Nat.pow_succ'] at t1
    rw [List.length_cons] at l
    rw [List.sum_cons] at u w
    obtain ⟨V,E,H⟩ := w
    rw [EntradaDirecta.sumarPeso,p] at E
    obtain ⟨q,A,B,C⟩ := rigido x y base (by omega) s t1 p (by omega)
    obtain ⟨W,N,P⟩ := nivelReal v r (by omega)
    rw [show V=q+W by omega,← Nat.add_assoc,← Nat.add_assoc] at H
    have siguiente := Nivel.agregar n dur C B (by omega) (quitar (superior N) H)
    have bajo := minimo x final (r:=q+W) (j:=i+L.sum)
      (by rw [EntradaDirecta.sumarPeso,p]; omega)
      (by rw [sumar,p,pasos]) (by omega)
      (by rw [Nat.pow_add,Nat.pow_add]
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right C
            (Nat.pow_pos (by decide))) (Nat.mul_le_mul_left _ (superior N))) v ini
    refine .paso (acepta _ _ _ _ _ ?_) (by omega) s y p
      (ih siguiente (by omega) (by omega) ⟨W,P,H⟩)
    exact ⟨R,q,L.sum,W,n,dur,C,B,by rw [show 7-d=L.length by omega]; exact N,
      by omega,H,by omega,bajo⟩

def fila : Filtro := fun h d t k j =>
  (∃ p, Opcion h d t p j) ∧ (∃ i, Opcion h d t k i)

def Comprobacion : Prop :=
  ∀ h k a e, 20≤h → h≤35 → 2^h≤k → k<2^(h+1) → Lado k a e → ¬ Busca fila h 0 0 k a

theorem ocho (c : Comprobacion) {h k a e m b f : Nat} {L : List Nat} (v : 20≤h)
    (r : Lista h k a e m b f L) (u : L.sum≤400) (l : L.length=8) : False := by
  obtain ⟨x,y,i,j,q,s,t,_⟩ := extremos r
  have g := (OchoEnlace.reducir v r u (by omega)).1
  apply c h k a e v g (by omega) q x
  rw [Nat.pow_succ'] at q
  have base : 1048576≤2^h := Nat.pow_le_pow_right (by decide : 0<2) v
  obtain ⟨w,p,A,_⟩ := rigido x y base i (s (by omega)) q t u
  exact cubrir (fun _ _ _ _ _ o => ⟨⟨_,o⟩,⟨_,o⟩⟩) v r .cero
    (by omega) (by omega) ⟨w,p,by simpa using A⟩

theorem siete (c : Comprobacion) {h k a e m b f : Nat} {L : List Nat} (v : 20≤h)
    (r : Lista h k a e m b f L) (u : L.sum≤400) : L.length≤7 := by
  induction r with
  | fin => simp
  | paso x s q p l r ih =>
    rw [List.sum_cons] at u
    have := ih (by omega)
    apply Nat.le_of_not_lt
    intro z
    exact ocho c v (.paso x s q p l r) (by rw [List.sum_cons]; omega)
      (by rw [List.length_cons] at z ⊢; omega)

#print axioms superior
#print axioms quitar
#print axioms nivelReal
#print axioms cubrir
#print axioms ocho
#print axioms siete
end PlanOcho
