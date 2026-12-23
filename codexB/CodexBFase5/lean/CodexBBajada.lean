import CodexBMismaVuelta

/- Codex B · Si desde la cima se baja por debajo de todo su árbol
   sin cruzarla de nuevo hacia arriba, la misma prueba sirve al levantar. -/
namespace CodexBBajada
open Salidas Reinicios CodexBPrimerExceso CodexBArbolCima CodexBCopia
open CodexBTraslado CodexBCertificadoLocal CodexBMarcasAltura CodexBDespuesCima
variable {b c p x z u v H i j k d : ℕ} {f : ℕ → ℕ}

def Baja (b d : ℕ) := (∀ j≤d, iterar j (b+1)≤b+1) ∧
  ∀ z, Zona b z → iterar d (b+1)<z

theorem pendiente (h : 0<p) (l : i≤H) (t : iterar i z=p)
    (w : iterar j p≤z) : 3^peso j p*3^H ≤ 2^j*CodexBTraslado.paso H i z := by
  have a := BasesPadres.cota i z
  rw [t] at a
  have g := BasesPadres.cota j p
  have e : 3^peso i z*3^peso j p ≤ 2^j*2^i := by
    apply Nat.le_of_mul_le_mul_right _ h
    linarith only [Nat.mul_le_mul_left (2^j) a, Nat.mul_le_mul_left (3^peso i z) g,
      Nat.mul_le_mul_left (2^j*3^peso i z) w]
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^peso i z by positivity)
  rw [mul_left_comm (3^_) (2^_),cuenta l,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ e

theorem comparar (h : 0<p) (r : Par p H k z u) (w : iterar j p≤z)
    (g : 2^j∣k) : iterar j (p+3^H*k)+z ≤ iterar j p+u := by
  obtain ⟨i,l,t,rfl⟩ := r
  have a := pendiente h l t w
  obtain ⟨m,rfl⟩ := g
  have q := Nat.mul_le_mul_right m a
  rw [mul_left_comm (3^_) (2^_),(alzar _ _ _).1]
  linarith only [q]

theorem alzar_bajada (w : Baja b d) (g : 2^d∣k)
    (r : ∀ u, Zona c u → ∃ z, Par (b+1) H k z u ∧ Zona b z)
    (e : c=b+3^H*k) : Baja c d := by
  have t : c+1=b+1+3^H*k := by omega
  constructor
  · intro i l
    have a := comparar (by omega : 0<b+1) (cima (b+1) H k) (w.1 i l)
      (dvd_trans (pow_dvd_pow 2 l) g)
    rw [t]
    have := w.1 i l
    omega
  intro u m
  obtain ⟨z,p,q⟩ := r _ m
  have f := w.2 z q
  have a := comparar (by omega : 0<b+1) p f.le g
  rw [t]
  omega

theorem cierra (w : Baja b d) (p : Zona b x) (l : x≤b) :
    Cierra b x := by
  obtain ⟨a,r,_⟩ := lider (pos p) l p
  refine ⟨l,p,a,r,?_⟩
  rintro ⟨y,u⟩
  have q := despues r.2.2.1 (by omega : b≤b+1) u.2.2.1
  have g : Sale (b+1) (iterar d (b+1)) y := by
    have e : ∀ i≤d, Sale (b+1) (iterar i (b+1)) y := by
      intro i
      induction i with
      | zero => exact fun _=>q
      | succ i ih =>
        intro j
        have s := ih (by omega)
        rw [sumar]
        cases s with
        | fuera h => have := w.1 i (by omega);omega
        | dentro _ t => exact t
    exact e _ le_rfl
  exact u.2.2.2 _ (BasesPadres.positivo _ _ (by omega)) (w.2 a r.2.2.1) g

theorem alzar (a : 3^(H+H)<b+1) (h : 0<H) (r : Corto b H)
    (w : Baja b d) (g : 2^d∣k) (e : c=b+3^H*k) : Baja c d := by
  apply alzar_bajada w g _ e
  intro u s
  obtain ⟨z,f,t⟩ := completo a h r e s
  exact ⟨z,t,f⟩

end CodexBBajada
#print axioms CodexBBajada.pendiente
#print axioms CodexBBajada.comparar
#print axioms CodexBBajada.cierra
#print axioms CodexBBajada.alzar
