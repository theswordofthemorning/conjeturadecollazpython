import CodexBTramoLocal

/- Codex B · Si una progresión reproduce un tramo desde su propio
   punto inicial, los interceptos de ese tramo son los físicos.
   No se requiere que su paso sólo tenga factores dos y tres. -/
namespace CodexBRectaFisica
open CodexBFlechaAfin CodexBRecorrido CodexBLimiteL CodexBEntorno
variable {F : ℕ → ℕ} {x y u v z n : ℕ}

theorem intercepto (h : Afin F x y) (p : 0<u)
    (w : ∀ t, 0<t → F (x+u*t)=z+v*t) : y=z := by
  obtain ⟨a,b,q,_,_,e⟩ := h
  have f (k : ℕ) (l : 0<k) : y+b*u*k=z+v*a*k := by
    rw [mul_assoc,mul_assoc,←e _ (Nat.mul_pos p l),←w _ (Nat.mul_pos q.pos l),
      mul_left_comm]
  have := f 1 (by decide)
  have := f 2 (by decide)
  omega

theorem origen (p : 0<u) (h : ∀ t, L^[n] (x+u*t)=L^[n] x+v*t) :
    limite^[n] x=L^[n] x :=
  intercepto (iterada _ _) p (fun _ _=>h _)

theorem misma (p : 0<u) (h : ∀ t, L^[n] (x+u*t)=y+v*t) (t : ℕ) :
    limite^[n] (x+u*t)=y+v*t := by
  apply intercepto (iterada _ _) p
  intro k _
  rw [add_assoc,←mul_add,h,mul_add,add_assoc]

end CodexBRectaFisica

#print axioms CodexBRectaFisica.intercepto
#print axioms CodexBRectaFisica.origen
#print axioms CodexBRectaFisica.misma
