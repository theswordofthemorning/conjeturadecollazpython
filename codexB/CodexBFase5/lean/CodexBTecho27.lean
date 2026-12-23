import CodexBPrecio27

/- Codex B · Para cualquier altura relativa prescrita basta añadir
   una cantidad explícita de tritos. La vuelta de diez pasos no cambia. -/
namespace CodexBTecho27
open Salidas Reinicios CodexBRectas CodexBBarrera27 CodexBPrecioTecho
open CodexBPrimeraAcotada CodexBPrecio27 CodexBLlegadaAcotada CodexBRetiro27
variable {x y b i q C K t : ℕ}

def X (K t : ℕ) := 27+2^59*(3^K*t)
def param (K t : ℕ) := 3^(K-17)*t

theorem nombre (u : 17≤K) (t : ℕ) : X K t=valor inicio (param K t) := by
  change 27+2^59*(3^K*t)=27+2^59*3^17*(3^(K-17)*t)
  rw [mul_assoc,←mul_assoc (3^17),←pow_add,Nat.add_sub_of_le u]

theorem credito (v : 0<q) (w : 0<C) (m : 60*C≤K) :
    2*(C*(27+2^58*q))*46<K*(3^37*q) := by
  calc
    _ ≤ C*q*(92*(27+2^58)) := by
      linarith only [Nat.mul_le_mul_left C (show 1≤q by omega)]
    _ < C*q*(60*3^37) := Nat.mul_lt_mul_of_pos_left (by decide +kernel) (by positivity)
    _ = 60*C*(3^37*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ m

theorem prohibido (v : 0<q) (r : 3^K∣q) (w : 0<C) (m : 60*C≤K) :
    ¬Visita (27+2^58*q) 58 (C*(27+2^58*q)) := by
  rintro ⟨y,i,_,l,f,h⟩
  rw [(alzar _ _ _).1,datos.1,datos.2.1] at f
  obtain ⟨z,c,p,_,u,_,g,e,_⟩ := deshace (by decide) f h
    (dvd_mul_of_dvd_right r _) (credito v w m)
  have a : 27≤z := by
    by_contra! t
    exact CodexBControles.primer27.2 58 (by decide)
      ⟨z,p,t,i,g.trans datos.1.symm⟩
  have k : 2^i*c<2^58*q := by omega
  have t : 2^i*3^37<2^58*3^peso i z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    rw [mul_assoc,←e,mul_assoc (2^58),mul_left_comm (2^i),mul_left_comm (2^58)]
    exact Nat.mul_lt_mul_of_pos_left k (by positivity)
  obtain ⟨rfl,rfl⟩ := alcanza g t.le
  rw [datos.2.1] at t
  exact (lt_irrefl _ t)

theorem fecha (v : 0<t) (w : 171≤C) (m : 60*C≤K)
    (l : valor cumbre (param K t)≤b) (u : b≤C*X K t) :
    PrimeroBajo (X K t) 59 b := by
  have e := nombre (by omega : 17≤K) t
  have r : Cita (X K t) 59 b := by rw [e];exact cita l
  refine ⟨r,?_⟩
  intro i a s
  have g := sigue s (by omega : i≤58) (fun j q=>r.1 j (by omega))
  have f : Visita (X K t) 58 (C*X K t) := by
    obtain ⟨y,k,p,z,h,d⟩ := g
    exact ⟨y,k,p,z,h,amplia d u⟩
  rw [X,show 2^59=(2:ℕ)^58*2 by rfl,mul_assoc] at f
  exact prohibido (by positivity) (dvd_mul_of_dvd_right (dvd_mul_right (3^K) t) 2)
    (by omega) m f

end CodexBTecho27

#print axioms CodexBTecho27.credito
#print axioms CodexBTecho27.prohibido
#print axioms CodexBTecho27.fecha
