import CodexBBajada

/- Codex B · Misma vuelta completa, con sus nombres y sus cimas afines.
   El módulo sólo depende de los dos plazos elegidos. -/
namespace CodexBProgresionCopia
open Salidas Reinicios CodexBArbolCima CodexBCopia CodexBPrimerExceso
open CodexBCertificadoLocal CodexBMarcasAltura CodexBBajada CodexBFila
open CodexBRecorrido CodexBCima CodexBTraslado
variable {b c K H i d x y z : ℕ} {f : ℕ → ℕ}

def Modulo (K H : ℕ) := 2^(K+1)*3^H
def Modelo (K H x : ℕ) := Admite x ∧ 0<H ∧ ∃ b i, i≤K ∧ 3^(H+H)<b+1 ∧
  Corto b H ∧ Llega b i x ∧ Baja b (K-i)
def Replica (x y : ℕ) := ∃ b c f, Copia b c f ∧ Cierra b x ∧ Cierra c y ∧ f x=y

theorem interior (e : Llega b i x) (a : Admite x) (l : Baja b d) : x≤b := by
  have z := fin e
  by_contra! w
  have u : x=b+1 := by have := tope z;omega
  cases d with
  | zero => have h : b+1<x := l.2 x z;omega
  | succ d =>
    have h : T (b+1)≤b+1 := l.1 1 (by omega)
    have m := (crece a.1).1
    rw [u] at m
    omega

theorem periodo (r : Replica x y) (a : Admite x) (j : ℕ) :
    Admite y ∧ (L^[j] y=y ↔ L^[j] x=x) := by
  obtain ⟨b,c,f,g,h,w,rfl⟩ := r
  exact ⟨(g.admite h.2.1).mpr a,(g.vuelta h w a j).2.2⟩

def aumento (K i x : ℕ) := 2^(K-i+1)*3^peso i x

theorem origen (u : i≤K) (v : i≤H) (x : ℕ) :
    CodexBTraslado.paso H i x*aumento K i x=Modulo K H := by
  have h : K-i+1+i=K+1 := by omega
  unfold aumento Modulo
  rw [mul_left_comm]
  rw [mul_comm (CodexBTraslado.paso H i x),cuenta v,←mul_assoc,←pow_add,h]

theorem traslada (w : Modelo K H x) :
    ∃ b A, Cierra b x ∧ 0<A ∧ Corto b H ∧ ∀ t, ∃ c f, Copia b c f ∧
      Cierra c (x+Modulo K H*t) ∧ f x=x+Modulo K H*t ∧
      ∀ z j, Zona b z → j≤H → iterar j z=b+1 →
        f z=z+CodexBTraslado.paso H j z*A*t := by
  obtain ⟨p,h,b,i,l,a,r,e,q⟩ := w
  have u := interior e p q
  have v := menos h r e
  let A := aumento K i x
  refine ⟨b,A,CodexBBajada.cierra q (fin e) u,by unfold A aumento;positivity,r,?_⟩
  intro t
  let c := b+3^H*(A*t)
  have g : 2^(K-i+1)∣A*t := dvd_mul_of_dvd_left (dvd_mul_right _ _) t
  have j : 2∣A*t := dvd_trans (dvd_pow_self _ (by omega : K-i+1≠0)) g
  obtain ⟨f,m,s⟩ := levanta a h r (c:=c) (k:=A*t) rfl j
  have o : f x=x+Modulo K H*t := by
    rw [s x i (fin e) v.le e.1,←mul_assoc,origen l v.le]
  have y : Baja c (K-i) :=
    CodexBBajada.alzar a h r q (dvd_trans (pow_dvd_pow 2 (by omega : K-i≤K-i+1)) g) rfl
  refine ⟨c,f,?_,?_,o,?_⟩
  · exact m
  · rw [←o]
    exact CodexBBajada.cierra y (m.envia (fin e)) ((m.interior (fin e)).mpr u)
  intro z j t1 t2 t3
  rw [s _ _ t1 t2 t3,←mul_assoc]

theorem copia (w : Modelo K H x) (t : ℕ) : Replica x (x+Modulo K H*t) := by
  obtain ⟨b,_,q,_,_,s⟩ := traslada w
  obtain ⟨c,f,g,r,h,_⟩ := s t
  exact ⟨b,c,f,g,q,r,h⟩

end CodexBProgresionCopia
#print axioms CodexBProgresionCopia.periodo
#print axioms CodexBProgresionCopia.origen
#print axioms CodexBProgresionCopia.traslada
#print axioms CodexBProgresionCopia.copia
