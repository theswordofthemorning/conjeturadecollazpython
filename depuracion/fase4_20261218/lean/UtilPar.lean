import CortePar

/- Los puntos en el extremo derecho menos una unidad, con h>0,
   satisfacen la banda pero son incompatibles con una reunión en
   la racha. Se retiran sólo esos puntos de la hipótesis. -/
namespace RelojPar
open Salidas Reinicios Cota
variable {a x y z n v D B L h t : ℕ}

def util (a h z : ℕ) := ¬(0<h ∧ z+1=3^h*(iterar 16 a+1))

def protege (a : ℕ) :=
  ∀ z n h, 0 < z → banda h (iterar 16 a) (iterar n z) → util a h (iterar n z) →
    a ≤ z ∧ (z*3^peso 16 a < 2^16*(iterar 16 a+1) →
      2^16*3^peso n z ≤ 2^n*3^(peso 16 a+h))

theorem resta_util {c : ℕ} (e : x=origen a B v)
    (r : 2^n ∣ iterar 16 x+1)
    (d : y=z+2^L*c) (w : 3^peso L y*c=3^(peso 16 a+B+h)*v)
    (q : iterar n (iterar L y)=iterar n (iterar 16 x)) :
    util a h (iterar L z) := by
  rintro ⟨u,b⟩
  apply inconsistente r u _ q
  rw [d,(alzar _ _ _).2] at w
  rw [d,(alzar _ _ _).1,w,add_right_comm _ _ 1,b,(salida e).1,
      pow_add 3 (peso 16 a+B) h]
  ring

theorem sobrepasa (ha : 0<a) (hw : 11 ≤ peso 16 a) (p : protege a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x+1) (m : y<x)
    (q : iterar D y=iterar (16+n) x) : peso 16 a+B+n < peso D y := by
  obtain ⟨f,d⟩ := salida e
  obtain ⟨b,r'⟩ := r
  rw [sumar] at q
  have l : x < iterar 16 x := supera (by omega) (d.symm ▸ hw)
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le (ImparesSocio.mas_largo r' (lt_trans m l) q).le
  rw [add_comm] at g
  subst D
  rw [sumar] at q
  rw [sumaPeso]
  let j := n-peso n (iterar k y)
  have w : banda j (iterar 16 a+3^(peso 16 a+B)*v) (iterar k y) := f ▸ estrecha r' q
  suffices peso 16 a+B+j < peso k y by
    unfold j at this
    omega
  by_contra! a'
  obtain ⟨c,hc⟩ := dvd_trans (pow_dvd_pow 3 a') (dvd_mul_right (3^(peso 16 a+B+j)) v)
  have u := lt_trans ha (supera ha hw)
  obtain ⟨z,hz,hz',f',b'⟩ := resta u w hc.symm
  have eu := resta_util e (show 2^n ∣ iterar 16 x+1 from ⟨b,r'⟩) hz' hc.symm q
  obtain ⟨h1,h2⟩ := p z k j hz b' eu
  have x' : x=a+2^16*(3^B*v) := e
  have t' := compara hc.symm (show 2^k*c<2^16*(3^B*v) by omega)
  rw [f'] at t'
  exact t'.not_ge (h2 (mira b' t'))

theorem extrae_util (ha : 0<a) (hw : 11 ≤ peso 16 a) (p : protege a)
    (e : x=origen a B v) (r : 2^n ∣ iterar 16 x+1) (m : y<x)
    (q : iterar D y=iterar (16+n) x) :
    ∃ t L h z, 0<t ∧ D=t+L+n ∧ sitio a B L h z ∧ z%2=1 ∧
        iterar t y=z+2^L*v ∧ util a h (iterar L z) ∧ h ≤ n := by
  have w := sobrepasa ha hw p e r m q
  obtain ⟨t,k,d,f⟩ := ImparesSocio.tramo w.le
  have g := tope k (iterar t y)
  have j : 0 < t := by
    rw [d,sumaPeso,f] at w
    have := tope t y
    omega
  obtain ⟨i,c⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
  rw [add_comm] at c
  subst k
  rw [sumaPeso] at f
  let z := iterar i (iterar t y)
  let h := n-peso n z
  have b : peso i (iterar t y)=peso 16 a+B+h := by
    have := tope n z
    unfold h z at *
    omega
  have qr := q
  rw [d,sumar,sumar,sumar] at q
  obtain ⟨v',r'⟩ := r
  have g' := estrecha r' q
  rw [(salida e).1] at g'
  obtain ⟨u,s,e'⟩ := separacion (lt_trans ha (supera ha hw)) b g'
  obtain ⟨t',L,z',p',q',odd,si,o⟩ := impar (by omega) s e'
  have d' : D=t'+L+n := by omega
  exact ⟨t',L,h,z',by omega,d',si,odd,o,
         elimina e ⟨v',r'⟩ d' si.2.1 o qr,Nat.sub_le _ _⟩

#print axioms resta_util
#print axioms sobrepasa
#print axioms extrae_util
end RelojPar
