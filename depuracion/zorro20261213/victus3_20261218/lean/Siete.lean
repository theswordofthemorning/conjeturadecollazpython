import IdentidadBase

namespace Siete
open IdentidadBase Salidas Reinicios
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/- Siete formas de sitio. Las 19 filas indican en este orden
   q, k, b, m, g, s, r. Usar t=b+3^q*u. El precio del socio
   corresponde a una pendiente relativa 2^k/3^(q+2). -/
abbrev Fila := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def tabla : List Fila := [
    (5, 11, 37, 20635327, 1, 0, 7),
    (5, 11, 131, 72554943, 1, 0, 5),
    (7, 14, 227, 111625983, 2, 0, 5),
    (7, 14, 338, 166123167, 1, 0, 5),
    (7, 14, 442, 217183591, 1, 0, 7),
    (7, 14, 469, 230439663, 1, 0, 7),
    (7, 14, 520, 255478911, 1, 0, 5),
    (7, 14, 523, 256951807, 1, 0, 7),
    (7, 14, 668, 328141823, 1, 0, 7),
    (7, 14, 807, 396386047, 4, 202, 0),
    (7, 14, 1022, 501943655, 1, 0, 5),
    (7, 14, 1049, 515199727, 1, 0, 5),
    (7, 14, 1103, 541711871, 1, 0, 5),
    (7, 14, 1322, 649233343, 1, 0, 5),
    (7, 14, 1393, 684091903, 4, 0, 55),
    (7, 14, 1538, 755281919, 2, 8, 0),
    (7, 14, 1828, 897661951, 3, 53, 0),
    (7, 14, 1945, 955104927, 1, 0, 7),
    (7, 14, 2127, 1044460671, 1, 0, 7)]

def sitio (g s r x : Nat) := 3^g*x+s-r

def control (f : Fila) :=
  let (q,k,b,m,g,s,r) := f
  decide (b<3^q ∧ 0<m ∧ m<n b ∧ 2^(16+k)<589824*3^q ∧
    r≤3^g*X 0+s ∧ peso (16+k) m=13+q+g ∧
    iterar (16+k) m+r=3^g*X b+s)

theorem bases : tabla.length=19 ∧ tabla.all control=true := by decide +kernel

theorem al_sitio {q k b m g s r : Nat} (h : (q,k,b,m,g,s,r) ∈ tabla) (u : Nat) :
    let t := b+3^q*u
    let v := m+2^(16+k)*u
    0<v ∧ v<n t ∧ iterar (16+k) v=sitio g s r (X t) := by
  have he := List.all_eq_true.mp bases.2 _ h
  unfold control at he
  dsimp only at he ⊢
  obtain ⟨_,h0,hm,hp,_,hw,hy⟩ := of_decide_eq_true he
  refine ⟨by omega,?_,?_⟩
  · have ht := Nat.mul_le_mul_right u (Nat.le_of_lt hp)
    unfold n at *
    rw [Nat.mul_add,← Nat.mul_assoc]
    omega
  · rw [(alzar _ _ _).1,hw]
    have ex : X (b+3^q*u) = X b+3^(13+q)*u := by
      unfold X
      rw [Nat.mul_add,← Nat.add_assoc,Nat.pow_add, Nat.mul_assoc]
    have es : 3^(13+q+g)*u=3^g*(3^(13+q)*u) := by
      rw [Nat.add_comm (13+q),Nat.pow_add,Nat.mul_assoc]
    unfold sitio
    rw [ex, Nat.mul_add, es]
    omega

def directo (a h g s r : Nat) : Bool :=
  let x := X a
  let y := sitio g s r x
  decide (r≤3^g*x+s ∧ iterar h x=iterar h y ∧ peso h x=peso h y+g)

theorem traslada {a h g s r : Nat} (p : directo a h g s r=true) (v : Nat) :
    iterar h (X (a+2^h*v)) = iterar h (sitio g s r (X (a+2^h*v))) := by
  unfold directo at p
  dsimp only at p
  obtain ⟨hb,hy,hw⟩ := of_decide_eq_true p
  have ex : X (a+2^h*v)=X a+2^h*(1594323*v) := by
    unfold X
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm (2^h)]
  have ey : sitio g s r (X (a+2^h*v)) =
      sitio g s r (X a) + 2^h*(3^g*(1594323*v)) := by
    unfold sitio
    rw [ex,Nat.mul_add,Nat.mul_left_comm (3^g) (2^h)]
    omega
  rw [ey,ex,(alzar _ _ _).1,(alzar _ _ _).1,hy,hw,Nat.pow_add,Nat.mul_assoc]

theorem familia {q k b m g s r a h : Nat} (f : (q,k,b,m,g,s,r) ∈ tabla)
    (p : directo a h g s r=true) (u v : Nat) (e : b+3^q*u=a+2^h*v) :
    let t := b+3^q*u
    let y := m+2^(16+k)*u
    0<y ∧ y<n t ∧ iterar (16+h) (n t)=iterar (16+k+h) y := by
  obtain ⟨hy,hn,hi⟩ := al_sitio f u
  refine ⟨hy,hn,?_⟩
  rw [sumar,entrada,sumar (16+k),hi,e]
  exact traslada p v

theorem rama (v : Nat) :
    let t := 237003+279936*v
    let y := 116360503039+137438953472*v
    0<y ∧ y<n t ∧ iterar 23 (n t)=iterar 37 y := by
  have h := familia (q:=7) (k:=14) (b:=807) (m:=396386047) (g:=4) (s:=202)
    (r:=0) (a:=75) (h:=7) (by decide +kernel) (by decide +kernel)
    (108+128*v) (1851+2187*v) (by omega)
  dsimp only at *
  rw [show 807+3^7*(108+128*v)=237003+279936*v by omega,
      show 396386047+2^(16+14)*(108+128*v)=116360503039+137438953472*v by omega] at h
  exact h

#print axioms bases
#print axioms al_sitio
#print axioms traslada
#print axioms familia
#print axioms rama
end Siete
