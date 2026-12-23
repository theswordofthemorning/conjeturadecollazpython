import CodexBFechasInversas

/- Codex B · Recuento uniforme del árbol de entradas.
   none significa precisión insuficiente o comparación no uniforme. -/
namespace CodexBContarRectas
open CodexBRectas CodexBInversasRectas CodexBFechasInversas CodexBPrimerExceso
variable {b y : Recta} {d t n : ℕ}

def decidir (b z : Recta) (s : Option ℕ) : Option ℕ :=
  if lt b z then some 0 else if le z b then s else none

def cuenta (b : Recta) : ℕ → Recta → Option ℕ
  | 0,_ => none
  | d+1,y =>
    if y.paso%3=0 then
      let a := decidir b (doble y) (cuenta b d (doble y))
      let c := if y.base%3=2 then decidir b (impar y) (cuenta b d (impar y)) else some 0
      match a,c with
      | some u,some v => some (u+v+1)
      | _,_ => none
    else none

theorem trozo_valido {z : Recta} (t : ℕ)
    (ih : ∀ {m}, cuenta b d z=some m → son (rutas (valor b t) (valor z t)) m)
    (h : decidir b z (cuenta b d z)=some n) :
    son (trozo (valor b t) (valor z t)) n := by
  unfold decidir at h
  unfold trozo
  split at h
  · rename_i l
    rw [ite_eq_right (estricto l t).not_ge,←Option.some.inj h]
    exact vacio
  split at h
  · rename_i l
    rw [ite_eq_left (menor l t)]
    exact ih h
  contradiction

theorem certificado (h : cuenta b d y=some n) (t : ℕ) :
    son (rutas (valor b t) (valor y t)) n := by
  induction d generalizing n y with
  | zero => contradiction
  | succ d ih =>
    rw [cuenta] at h
    split at h
    · rename_i g
      simp only at h
      split at h
      · rename_i m k ha hc
        rw [←Option.some.inj h]
        apply suma
        · rw [←multiplicar]
          exact trozo_valido t ih ha
        · obtain ⟨q,w⟩ := Nat.dvd_of_mod_eq_zero g
          have f : valor y t%3=y.base%3 := by
            simp only [valor,w,mul_assoc];omega
          unfold derecho
          rw [f]
          split at hc
          · rename_i l
            have r : (2*valor y t-1)/3=valor (impar y) t := by
              simp only [impar,valor,w,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<3)]
              omega
            rw [ite_eq_left l,r]
            exact trozo_valido t ih hc
          rename_i l
          rw [ite_eq_right l,←Option.some.inj hc]
          exact vacio
      contradiction
    contradiction

theorem contar (h : cuenta b d y=some n) (m : lt b y=true) (t : ℕ) :
    {z | Sale (valor b t) z (valor y t)}.ncard=n := by
  rw [←total (estricto m t)]
  exact (certificado h t).2

end CodexBContarRectas

#print axioms CodexBContarRectas.certificado
#print axioms CodexBContarRectas.contar
