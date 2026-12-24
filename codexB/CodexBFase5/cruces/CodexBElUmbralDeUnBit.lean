import CodexBElPrimerSitioDeTiempoMinimo

/- Codex B · R332. Altura óptima para identificar cada sitio con las cuatro cifras y la paridad corregida del reloj clásico. -/
namespace CodexBElUmbralDeUnBit
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta impares)
open CodexBPalabrasDeCincoLetras (pasos avanza)
open CodexBUltimoTipoSuficiente (Filas exacta relojes)
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBLaParidadQueFaltaba (bit tipo8 clasico congruencia recupera)
open CodexBCincoLetras (de_sitio)
open CodexBElPrimerSitioDeTiempoMinimo (minimo coef cumple primero)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z n k i j w H r L P : ℕ}
set_option maxHeartbeats 1750000

def VeTodo (H k : ℕ) := ∀ x<H, ∀ y<H, Sitio x → Sitio y →
    Igual x y k → bit x k=bit y k → x=y

def techo (k : ℕ) := (9+coef k)*2^k

theorem limites (k : ℕ) : 12*2^k≤techo k ∧ techo k≤15*2^k :=
  ⟨Nat.mul_le_mul_right _ (by have := cumple k;omega : 12≤9+coef k),
    Nat.mul_le_mul_right _ (by have := cumple k;omega : 9+coef k≤15)⟩

theorem separa (p : Sitio x) (q : Sitio y) (a : x<y) (h : Igual x y k)
    (g : bit x k=bit y k) : techo k≤y+1 := by
  have b := Nat.le_of_dvd (show 0<y-x by omega)
    ((Nat.modEq_iff_dvd' a.le).mp ((congruencia p q).mpr ⟨h,g⟩))
  rcases lt_or_eq_of_le (cotas x k).1 with l|l
  · have t := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤tiempo x k from l)
    rw [pow_succ] at t
    have := limites k
    omega
  have v := primero p l.symm
  rw [techo,add_mul]
  rw [←l] at b
  omega

theorem iguales (k : ℕ) :
    ∃ x y, x<y ∧ y+1=techo k ∧ Sitio x ∧ Sitio y ∧
       Igual x y k ∧ bit x k=bit y k := by
  let x := coef k*2^k-1
  let y := x+9*2^k
  have t := Nat.two_pow_pos k
  have m := cumple k
  have a : x+1=coef k*2^k := Nat.sub_add_cancel (by omega)
  have b : Sitio x := .inl (by omega)
  have c : Sitio y := .inl (by unfold y;omega)
  have d : tiempo x k=k := (minimo b k).mpr (by rw [a];exact dvd_mul_left _ _)
  refine ⟨x,y,by unfold y;omega,by unfold y techo;rw [add_mul];omega,b,c,(congruencia b c).mp ?_⟩
  rw [d]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right x (9*2^k))).mpr (by simp)

theorem altura : VeTodo H k ↔ H<techo k := by
  constructor
  · intro h
    obtain ⟨x,y,a,b,p,q,c,d⟩ := iguales k
    by_contra! v
    exact a.ne (h x (by omega) y (by omega) p q c d)
  intro h x l y r p q g f
  rcases lt_trichotomy x y with a|a|a
  · have := separa p q a g f
    omega
  · exact a
  have := separa q p a (fun i t=>(g i t).symm) f.symm
  omega

theorem exacto : VeTodo (2^w) k ↔ w≤k+3 := by
  rw [altura]
  have m := limites k
  have t := Nat.two_pow_pos k
  constructor
  · intro g
    by_contra! v
    have a := Nat.pow_le_pow_right (by decide : 0<2) (show k+4≤w by omega)
    rw [pow_add] at a
    omega
  intro g
  have a := Nat.pow_le_pow_right (by decide : 0<2) g
  rw [pow_add] at a
  omega

end CodexBElUmbralDeUnBit
#print axioms CodexBElUmbralDeUnBit.limites
#print axioms CodexBElUmbralDeUnBit.separa
#print axioms CodexBElUmbralDeUnBit.iguales
#print axioms CodexBElUmbralDeUnBit.altura
#print axioms CodexBElUmbralDeUnBit.exacto
