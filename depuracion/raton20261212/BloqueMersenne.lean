/- Se cuentan exponentes, no semillas de T elegidas fuera de la rama. -/
import UmbralExtensiones
import FrecuenciaMersenne
import IndiceFijo
namespace Extensiones
open Salidas TresUnos Copa PodaM FrecuenciaRama PlazoRama SieteRelojes PruebaM

def U (n : Nat) := destino 0 n/2
def indice (n h j : Nat) := n+2^h*(2^h+j)
def libre (n h j : Nat) := 9^n*FijoP.Q h (2^h+j)

theorem doble (n : Nat) : destino 0 n=2*U n := by
  have := paridad 0 n
  unfold U
  omega

theorem nueve (n : Nat) : 8*U n+1=9^n := by
  have hh := escala 0 n
  rw [doble] at hh
  omega

theorem subir (n h j : Nat) : U (indice n h j)=U n+2^h*libre n h j := by
  have hh := nueve (indice n h j)
  unfold indice at hh
  rw [Nat.pow_add,FijoP.expansion h (2^h+j),Nat.mul_add (9^n),Nat.mul_one,
      Nat.pow_add 2 h 3] at hh
  have hv : 9^n*(2^h*2^3*FijoP.Q h (2^h+j))=8*(2^h*libre n h j) := by
    unfold libre
    rw [show 2^3=8 by decide]
    ac_rfl
  rw [hv] at hh
  have := nueve n
  unfold indice
  omega

theorem par (n h j : Nat) :
    U (indice n h j+7)=U (n+7)+2^h*(3^14*libre n h j) := by
  rw [show indice n h j+7=indice (n+7) h j by unfold indice; omega,subir]
  unfold libre
  rw [Nat.add_comm n 7,Nat.pow_add,Nat.mul_assoc]

theorem nivel {n h j : Nat} (hn : n<2^h) (hj : j<2^h) :
    (indice n h j).log2=h+h := by
  have hu := Nat.mul_le_mul_left (2^h) (Nat.succ_le_of_lt hj)
  have hp := Nat.two_pow_pos (h+h)
  unfold indice
  rw [Nat.pow_add 2 h h] at hp
  rw [Nat.mul_succ] at hu
  rw [Nat.log2_eq_iff (by rw [Nat.mul_add]; omega),Nat.pow_succ,Nat.pow_add,Nat.mul_add]
  omega

theorem orden_libre (n h : Nat) :
    ((List.range (2^h)).map (fun j => libre n h j%2^h)).Perm (List.range (2^h)) := by
  apply permutar_rango
  · exact fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  intro i j hi hj he
  have ha := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos h)
  have hb := Nat.mul_lt_mul_of_pos_left hj (Nat.two_pow_pos h)
  rw [←Nat.pow_add] at ha hb
  have ht : casilla 0 (n+2^h*2^h) (h+h) (2^h*i)=casilla 0 (n+2^h*2^h) (h+h) (2^h*j) := by
    change U (n+2^h*2^h+2^h*i)%2^(h+h)=U (n+2^h*2^h+2^h*j)%2^(h+h)
    rw [Nat.add_assoc,Nat.add_assoc n _ (2^h*j),←Nat.mul_add,←Nat.mul_add]
    change U (indice n h i)%_=U (indice n h j)%_
    rw [subir,subir,Nat.pow_add,Nat.add_mod,Nat.add_mod (U n) (2^h*libre n h j),
        Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,he]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) (unica _ _ _ _ _ ha hb ht)

theorem comienzo (n m : Nat) :
    Exito m 7 (destino 0 n) ↔ Apto m 0 14 (U n) (U (n+7)) := by
  unfold Exito
  rw [CotaRama.concatenar,doble,doble]
  simp [Apto,iterar,peso,T]

theorem sitios {n : Nat} (hn : 13≤n) :
    iterar (A n+3) (729*M (A n))=U n ∧ iterar (A n+3) (M (A n))=U (n+7) := by
  obtain ⟨h1,h2⟩ := finales hn 0
  rw [CotaRama.concatenar,doble] at h1
  rw [doble] at h2
  simp [iterar,T] at h1 h2
  exact ⟨h2,h1⟩

def fuera (n : Nat) := prueba n.log2 7 (destino 0 n)
def exitosM (n h : Nat) :=
  (List.range (2^h)).countP (fun j => fuera (indice n h j))

theorem fisico {n : Nat} (hn : 13≤n) : fuera n=true ↔ Encuentro n n.log2 := by
  rw [fuera,comprobacion,criterio hn (Nat.log2_self_le (by omega))]

theorem total {n h : Nat} (hn : n<2^h) :
    exitosM n h=tras h h 0 14 (U n) (U (n+7)) := by
  unfold exitosM tras cuenta
  conv => rhs; rw [← (orden_libre n h).countP_eq,List.countP_map]
  apply List.countP_congr
  intro j hj
  simp only [Function.comp_apply,fuera,comprobacion,nivel hn (List.mem_range.mp hj),comienzo,
    subir,par]
  rw [mismos_bits (t:=libre n h j%2^h) _ _ _ _ (Nat.mod_mod _ _),←prefijo,Nat.pow_zero,Nat.one_mul]

def RequisitoM := ∀ n, 13≤n → FaltaM n → Pendiente (A n) →
    ∀ a, ∃ r, a≤r ∧ 2^(127*r)<exitosM n (128*r)

theorem criterio_mersenne : Mersenne ↔ RequisitoM := by
  constructor
  · intro hm n hn _ _ a
    obtain ⟨h1,h2⟩ := sitios hn
    have hx := hm (A n) (by unfold A; omega)
    have hy := (mismo_fin (NucleoPositivo.mersenne.mp hm (A n)
      (by unfold A; omega) (by unfold A; omega))).mp hx
    have ha : Llega (U n) := by rw [←h1,avanza]; exact hy
    have hb : Llega (U (n+7)) := by rw [←h2,avanza]; exact hx
    obtain ⟨r,hr,he⟩ := abundancia ha hb 0 14 (n+a)
    refine ⟨r,by omega,?_⟩
    rwa [total (by have := Nat.lt_two_pow_self (n:=128*r); omega : n<2^(128*r))]
  intro h
  apply frecuencia_mersenne.mpr
  intro n hn hf hp
  apply Ambos.ida
  apply volver (p:=0) (q:=14) (b:=A n+3)
  rw [(sitios hn).1,(sitios hn).2]
  intro a
  obtain ⟨r,hr,he⟩ := h n hn hf hp (n+a)
  refine ⟨r,by omega,?_⟩
  rwa [total (by have := Nat.lt_two_pow_self (n:=128*r); omega : n<2^(128*r))] at he

#print axioms orden_libre
#print axioms fisico
#print axioms total
#print axioms criterio_mersenne
end Extensiones
