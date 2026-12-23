import CodexBRectas

/- Codex B · Exploración exhaustiva y uniforme de toda llegada
   a una recta bajo un techo afín. Se permite fecha cero. -/
namespace CodexBInversasRectas
open Salidas CodexBRectas CodexBPrimerExceso CodexBPotencialCaja
variable {x y z b a : Recta} {i j n d u t : ℕ}

def doble (y : Recta) := escala 2 y
def impar (y : Recta) : Recta := ⟨(2*y.base-1)/3,2*(y.paso/3)⟩

theorem inv (e : T u=valor y t) (g : y.paso%3=0) :
    u=valor (doble y) t ∨ y.base%3=2 ∧ u=valor (impar y) t := by
  obtain ⟨c,h⟩ := Nat.dvd_of_mod_eq_zero g
  unfold T at e
  rw [doble,multiplicar]
  simp only [valor,impar,h,Nat.mul_div_cancel_left _ (by decide : 0<3),mul_assoc] at e ⊢
  split at e <;> omega

def protege (b a : Recta) : ℕ → Recta → Bool
  | 0,_ => false
  | d+1,y =>
    le a y && decide (y.paso%3=0) &&
    (lt b (doble y) || protege b a d (doble y)) &&
    (decide (y.base%3≠2) || lt b (impar y) || protege b a d (impar y))

theorem minimo (h : protege b a d y=true)
    (e : iterar i u=valor y t) (l : ∀ k < i, iterar k u≤valor b t) :
    valor a t≤u ∧ i<d := by
  induction d generalizing y i with
  | zero => simp [protege] at h
  | succ d ih =>
    simp only [protege,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨m,g⟩,r⟩,s⟩ := h
    cases i with
    | zero => exact ⟨(show u=valor y t from e).symm ▸ menor m t,by omega⟩
    | succ i =>
      rw [CodexBVisita.paso] at e
      have f := l i (by omega)
      have c : ∀ k < i, iterar k u≤valor b t := fun k t=>l k (by omega)
      rcases inv e g with w|⟨v,w⟩
      · have q := ih (r.resolve_left (fun z=>(estricto z t).not_ge (w ▸ f))) w c
        exact ⟨q.1,Nat.succ_lt_succ q.2⟩
      · have z : protege b a d (impar y)=true := s.resolve_left <| by
          rintro (j|j)
          · exact j v
          · exact (estricto j t).not_ge (w ▸ f)
        have q := ih z w c
        exact ⟨q.1,Nat.succ_lt_succ q.2⟩

theorem lider (p : 0<a.base) (m : le a b=true)
    (j : lt b y=true) (e : via b y n a=true) (h : protege b a d y=true) (t : ℕ) :
    Lider (valor b t) (valor y t) (valor a t) := by
  refine ⟨by unfold valor;omega,menor m t,sale e j t,?_⟩
  intro z _ l v
  obtain ⟨i,r,c⟩ := hasta v
  exact l.not_ge (minimo h r c).1

end CodexBInversasRectas

#print axioms CodexBInversasRectas.inv
#print axioms CodexBInversasRectas.minimo
#print axioms CodexBInversasRectas.lider
