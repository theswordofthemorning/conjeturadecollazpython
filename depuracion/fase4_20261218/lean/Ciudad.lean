import EntradaCiudad

/-!
  Una progresión infinita a elección del número de vueltas k,
  la espera s y el resto f de la parte impar. Primero se demuestra
  el resultado para cualquier cabecera que pase las comparaciones.
-/
namespace SegundaVuelta
open Salidas Reinicios

def corte (d k s : ℕ) := 16+d+(3*k+5)+(s+2)

def Danza (n d k s f : ℕ) : Prop :=
  ∃ u v q : ℕ,
    let m := elegido k u s f
    let b := fecha k s f+(s+2)
    0<u ∧ v+1=2^s*q ∧ q%4=f ∧ 9^k*u=16*v+13 ∧
    iterar (16+d) n+5=8^k*(2*u) ∧ 0<m ∧ m<n ∧
    Alta n n (corte d k s) ∧
    iterar (corte d k s-1) n ≠ iterar (b-1) m ∧
    iterar (corte d k s) n = iterar b m

theorem Danza.socio {n d k s f : ℕ} (h : Danza n d k s f) : Socio n := by
  obtain ⟨u,v,q,_,_,_,_,_,hm,hp,_,_,he⟩ := h
  exact ⟨_,hm,hp,_,_,he⟩

theorem ciudad {r d k s f : ℕ} (hc : Cabecera r d) (hk : 26≤k) (hf : f=1 ∨ f=3) :
    ∃ t₀, ∀ i : ℕ, Danza (r+589824*(t₀+periodo d k s*i)) d k s f := by
  obtain ⟨t₀,h⟩ := indices r d k s f hf
  refine ⟨t₀,?_⟩
  intro i
  let t := t₀+periodo d k s*i
  let n := r+589824*t
  obtain ⟨u,v,q,x,hu,ha,hb,he,hv,hq⟩ := h i
  change iterar 16 n=2^d*x at ha
  obtain ⟨hi,hl,hr⟩ := precioCiudad hc t
  change 2^d*(2*n)≤iterar 16 n at hl
  change iterar 16 n+2^d*5 < 2^d*(4*n) at hr
  rw [ha] at hl hr
  have h1 : 2*n≤x := Nat.le_of_mul_le_mul_left hl (by positivity)
  rw [←mul_add,hb,mul_left_comm (8^k)] at hr
  have h2 : 2*(8^k*u)<4*n := Nat.lt_of_mul_lt_mul_left hr
  obtain ⟨hx,h0⟩ := mitades d x
  have en : iterar (16+d) n=x := by rw [sumar,ha,hx]
  have a0 : Alta n n (16+d) := hi.sigue ha (h0.menor (by omega))
  obtain ⟨hc',h3⟩ := recorrido hk hb h1 he hv
  have h4 : iterar (16+d+(3*k+5)) n=3*v+2 := by rw [sumar,en,hc']
  have aux : Alta n n (corte d k s) := by
    unfold corte
    rw [add_assoc (16+d)]
    exact a0.sigue en h3
  obtain ⟨hm,hp,hs⟩ := eleccion (show 3≤k by omega) hu
    (show 8^k*u<2*n by omega) he hv hq hf
  obtain ⟨previo,cita⟩ := reloj h4 (j:=fecha k s f) (m:=elegido k u s f) rfl hs
  refine ⟨u,v,q,hu,hv,hq,he,by rw [en,hb],hm,hp,aux,?_,cita⟩
  change iterar (corte d k s-1) n ≠ iterar (fecha k s f+(s+2)-1) (elegido k u s f)
  rw [show corte d k s-1=16+d+(3*k+5)+(s+1) by unfold corte;omega,
      show fecha k s f+(s+2)-1=fecha k s f+(s+1) by omega]
  exact previo

theorem alzarCabecera {r d : ℕ} (hc : Cabecera r d) (b : ℕ) :
    Cabecera (r+65536*b) d := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hc
  have aux : avance (r+65536*b) = avance r := by
    unfold avance
    rw [show 65536*b=2^16*b by rfl,(alzar 16 r b).2]
  refine ⟨?_,?_,?_,by rw [aux];exact h3,by rw [aux];exact h4⟩
  · intro i hi
    let y := 2^(16-i)*b
    have e : 65536*b=2^i*y := by
      unfold y
      rw [←mul_assoc,←pow_add,show i+(16-i)=16 by omega]
      rfl
    obtain ⟨a,c⟩ := h0 i hi
    rw [e,(alzar i r y).1,(alzar i r y).2]
    exact ⟨Nat.add_le_add a (Nat.mul_le_mul_right y c),c⟩
  · have e : 2^d*(2*65536)≤3^peso 16 r := by
      unfold avance at h3
      rw [pow_add, show 2*589824=2*65536*3^2 by rfl, ← mul_assoc] at h3
      exact Nat.le_of_mul_le_mul_right h3 (by decide)
    rw [show 65536*b=2^16*b by rfl,(alzar 16 r b).1]
    calc 2^d*(2*(r+2^16*b)) = 2^d*(2*r)+2^d*(2*65536)*b := by ring
         _ ≤ _ := Nat.add_le_add h1 (Nat.mul_le_mul_right b e)
  · have e : 3^peso 16 r≤2^d*(4*65536) := by
      unfold avance at h4
      rw [pow_add, show 4*589824=4*65536*3^2 by rfl, ← mul_assoc] at h4
      exact Nat.le_of_mul_le_mul_right (le_of_lt h4) (by decide)
    rw [show 65536*b=2^16*b by rfl,(alzar 16 r b).1]
    calc iterar 16 r+3^peso 16 r*b+2^d*5 = (iterar 16 r+2^d*5)+3^peso 16 r*b := by ring
         _ < 2^d*(4*r)+2^d*(4*65536)*b :=
           Nat.add_lt_add_of_lt_of_le h2 (Nat.mul_le_mul_right b e)
         _ = _ := by ring

#print axioms Danza.socio
#print axioms ciudad
#print axioms alzarCabecera
end SegundaVuelta
