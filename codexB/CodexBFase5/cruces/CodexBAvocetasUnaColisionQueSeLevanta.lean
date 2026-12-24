import CodexBAvocetasLejosDeAmbosBordes

/- Codex B · R715 · Avocetas. Una colisión temprana con dos incrementos compatibles proporciona otras del mismo desfase y peso previo arbitrariamente alto. -/
namespace CodexBAvocetasUnaColisionQueSeLevanta
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasInstalarUnDestino (ancho)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

structure Patron (g p q w y : ℕ) : Prop where
  unidad : y%3≠0
  izquierda : 2^(g+1)<y
  derecha : y+2^(g+1)<ancho g w
  cita : iterar (g+5) (y+ancho g w*p)=y+ancho g w*q

structure Paso (g p q w y e m b : ℕ) : Prop where
  inicial : Patron g p q w y
  avanza : 0<e
  residuo : m%3=0
  margen : m≤ancho g w*(3^e-1)
  entrada : m+ancho g w*(3^e-1)*p=2^(g+5)*b
  salida : m+ancho g w*(3^e-1)*q=3^peso (g+5) (y+ancho g w*p)*b

variable {g p q w y e m b s t : ℕ}

theorem geom (e n : ℕ) : ∃ t, 3^(e*n)=1+(3^e-1)*t := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨t,l⟩ := ih
    refine ⟨1+3^e*t,?_⟩
    rw [Nat.mul_succ,pow_add,l,mul_add (3^e-1)]
    have h : 0<3^e := by positivity
    rw [mul_one,mul_left_comm (3^e-1),mul_comm _ (3^e),mul_add (3^e),mul_one]
    omega

theorem escala (u : 3^s=1+(3^e-1)*t) (g w : ℕ) :
    ancho g (w+s)=ancho g w+ancho g w*(3^e-1)*t := by
  unfold ancho
  rw [pow_add,u]
  ring

theorem levanta (h : Paso g p q w y e m b) (u : 3^s=1+(3^e-1)*t) :
    Patron g p q (w+s) (y+m*t) := by
  have a := h.inicial
  have r (p : ℕ) : y+m*t+ancho g (w+s)*p=
      y+ancho g w*p+(m+ancho g w*(3^e-1)*p)*t := by rw [escala u];ring
  constructor
  · have f := a.unidad
    rw [Nat.add_mod,Nat.mul_mod,h.residuo]
    omega
  · exact a.izquierda.trans_le (Nat.le_add_right ..)
  · rw [escala u]
    have v := Nat.mul_le_mul_right t h.margen
    have k := a.derecha
    omega
  rw [r p,r q,h.entrada,h.salida,mul_assoc (2^(g+5)),(alzar ..).1,a.cita,mul_assoc]

theorem alto (h : Paso g p q w y e m b) (W : ℕ) :
    ∃ w'≥W, ∃ y', Patron g p q w' y' := by
  obtain ⟨t,f⟩ := geom e W
  have t₀ := Nat.le_mul_of_pos_left W h.avanza
  exact ⟨w+e*W,by omega,_,levanta h f⟩

end CodexBAvocetasUnaColisionQueSeLevanta
#print axioms CodexBAvocetasUnaColisionQueSeLevanta.geom
#print axioms CodexBAvocetasUnaColisionQueSeLevanta.escala
#print axioms CodexBAvocetasUnaColisionQueSeLevanta.levanta
#print axioms CodexBAvocetasUnaColisionQueSeLevanta.alto
