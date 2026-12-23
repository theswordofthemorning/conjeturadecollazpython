import CodexBRedEnUno

/- Codex B · Las etiquetas de una bola de radio R leen al menos
   los primeros 45+R bits del centro. No hace falta saber el valor
   absoluto de ninguno de los viajeros. -/
namespace CodexBBitsDeLaRed
open CodexBEncuentroDieciseis (viajero)
open CodexBCartografia (marca ventana Ruta anota enlace)
open CodexBBolaDeLaCarta (Vista)
open CodexBRedEnUno (Igual)
open Salidas (T iterar sumar)
open Reinicios (peso)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x X a A b B R k n i : ℕ} {F : ℕ → ℕ → Prop} {u : ℤ × ℤ}
set_option maxHeartbeats 2500000

theorem paridad (c : a%2=A%2) (f : T a ≡ T A [MOD 2^k]) :
    a ≡ A [MOD 2^(k+1)] := by
  have r : 2*T a ≡ 2*T A [MOD 2^(k+1)] := by
    rw [pow_succ']
    exact f.mul_left' 2
  rcases Nat.mod_two_eq_zero_or_one a with l|l
  · rw [show 2*T a=a by rw [T];split <;> omega,
        show 2*T A=A by rw [T];split <;> omega] at r
    exact r
  rw [show 2*T a=3*a+1 by rw [T];split <;> omega,
      show 2*T A=3*A+1 by rw [T];split <;> omega] at r
  exact Nat.ModEq.cancel_left_of_coprime
    ((Nat.Coprime.pow_left (k+1) (by decide : Nat.Coprime 2 3)) :
      (2^(k+1):ℕ).gcd 3=1) (Nat.ModEq.add_right_cancel' _ r)

theorem entero (e : ∀ i≤k, peso i a=peso i A) : a ≡ A [MOD 2^k] := by
  induction k generalizing a A with
  | zero => unfold Nat.ModEq;rw [pow_zero];omega
  | succ k ih =>
    have v := e 1 (by omega)
    rw [peso,peso,peso,peso] at v
    refine paridad (by omega) (ih ?_)
    intro i l
    have t := e (i+1) (by omega)
    rw [peso,peso] at t
    omega

theorem relevo (p : viajero a) :
    ∃ b, viajero b ∧ ∃ j<45, iterar j b = iterar 45 a :=
  CodexBUmbralExacto.fechas.mpr le_rfl _
    (CodexBUmbralDeVentanas.despues p (by decide : 0<45))

theorem lee (h : Vista R x X F) (p : viajero a)
    (e : F a A) (r : Ruta (ventana 45) a x n u) (t : n+k≤R) (l : i≤45+k) :
    peso i a=peso i A := by
  induction k generalizing a A n u i with
  | zero => exact h.pesos e _ (by omega)
  | succ k g =>
    by_cases j : i≤45
    · exact h.pesos e _ j
    obtain ⟨b,q,m,v,f⟩ := relevo p
    let w := marca b m-marca a 45
    have C : anota b m a 45 w := ⟨f,rfl⟩
    have z : enlace (ventana 45) b a w := ⟨q,p,m,45,v.le,le_rfl,C⟩
    have L := Ruta.paso z r
    obtain ⟨B,u⟩ := (h.izquierda b).mp ⟨_,by omega,_,L⟩
    have H := ((h.cita u e m v.le 45 le_rfl w).mp C).1
    have v₁ := g q u L (by omega) (i:=m+(i-45)) (by omega)
    rw [Cota.sumaPeso,Cota.sumaPeso,f,H,h.pesos u m v.le] at v₁
    rw [show i=45+(i-45) by omega,Cota.sumaPeso,Cota.sumaPeso,h.pesos e 45 le_rfl]
    omega

theorem bits (p : viajero x) (h : Igual R x X) : x ≡ X [MOD 2^(45+R)] := by
  obtain ⟨F,g⟩ := h
  exact entero (fun i l=>lee g p g.centro (.cero x) (by omega) l)

end CodexBBitsDeLaRed
#print axioms CodexBBitsDeLaRed.paridad
#print axioms CodexBBitsDeLaRed.entero
#print axioms CodexBBitsDeLaRed.lee
#print axioms CodexBBitsDeLaRed.bits
