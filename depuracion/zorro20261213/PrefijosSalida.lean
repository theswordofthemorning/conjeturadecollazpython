/- Se conserva cada prefijo del mismo origen. El número de pares y
   la suma normalizada no disminuyen. -/
import AltosReduccion
import BloquesSalida
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3100000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem recortaSuma {x h H : Nat} (l : h≤H)
    (b : sumaSalida H x<3^(peso H x+1)) :
    h-peso h x≤H-peso H x ∧ sumaSalida h x<3^(peso h x+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have u := datosSuma (h+r) x
  have v := datosSuma h x
  have f := datosSuma r (iterar h x)
  have d := cantidad r (iterar h x)
  rw [sumaPesos] at b u ⊢
  constructor
  · omega
  rw [Salidas.sumar,Nat.pow_add,Nat.mul_assoc,f,Nat.mul_add (2^h),
      Nat.mul_left_comm _ (3^_),v,Nat.mul_add (3^_), Nat.pow_add 3,
      Nat.mul_comm (3^(peso h x)) (3^_),Nat.mul_assoc] at u
  rw [show peso h x+peso r (iterar h x)+1=peso r (iterar h x)+(peso h x+1) by omega,
      Nat.pow_add] at b
  exact Nat.lt_of_mul_lt_mul_left (by omega : 3^(peso r (iterar h x))*sumaSalida h x <
    3^(peso r (iterar h x))*3^(peso h x+1))

def Falla (n H : Nat) : Prop :=
  let P := peso H n+2
  let y := iterar H n
  ¬ Listo n H P y ∧ ¬ Listo n H (P+1) (3*y+1) ∧ ¬ Listo n H (P+1) (3*y+2)

theorem prefijos {n s q x H : Nat} (lo : 11≤peso 16 n)
    (a : SinAltos n) (r : iterar 16 n+1=2^s*q) (o : q%2=1)
    (c : x+1=3^s*q) (hs : 4*(H-peso H x)+17≤s)
    (b : sumaSalida H x<3^(peso H x+1)) :
    ∀ h, 0<h → h≤H → Falla n (16+s+h) := by
  intro h hh l
  have d := recortaSuma l b
  have e : iterar (16+s) n=x := by
    have f := unos r
    rw [←Salidas.sumar] at f
    omega
  have t : iterar (16+s+h) n=iterar h x := by rw [Salidas.sumar,e]
  have w : peso (16+s+h) n+2=peso 16 n+2+s+peso h x := by
    rw [sumaPesos,e,sumaPesos,pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨q,r⟩)]
    omega
  unfold Falla
  rw [w,t]
  exact barrera lo a r o c hh (by omega) d.2

theorem fallaBloques {n s E q b : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (v : Altos.altos (n%589824)=true) (e : 0<E) (hs : 4*E+17≤s)
    (x : iterar 16 n+1=2^s*q) (c : 11*(3^s*q)+27=2^(4*E)*b) :
    ∀ h, 0<h → h≤4*E → Falla n (16+s+h) := by
  have d := pesoPendiente p
  have l : 2^12 ∣ iterar 16 n+1 := by
    rw [x]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 12≤s)) _
  have a := Altos.siete v p l
  have o : q%2=1 := by
    have k := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤4*E)) b
    rw [←c] at k
    have j : (3^s*q)%2=1 := by omega
    rw [Nat.mul_mod,imparTres] at j
    omega
  have y := unos x
  have z := c
  rw [←y] at z
  have f := (bloquesSalida z).1
  exact prefijos (by omega) a x o y (by omega) (sumaBloques z).2

#print axioms recortaSuma
#print axioms prefijos
#print axioms fallaBloques
end RamaImpar
