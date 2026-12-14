/- Comprobar las alturas por residuos. No se evalúan 2^46801538 ni los Mersenne altos. -/
import BloquesPotencia
import EjemplosUnBit

namespace VerticePotencia
open Salidas TresUnos FrecuenciaRama PruebaM

def Ficha (k z a g x p : Nat) :=
  let u := x+2^130*(3^p*z)
  0<x ∧ iterar 130 x≤2 ∧ iterar (130+k) u=a ∧ peso (130+k) u+p=g

instance (k z a g x p : Nat) : Decidable (Ficha k z a g x p) := by
  unfold Ficha
  infer_instance

theorem levantar_ficha {k z a g x p h w j q : Nat} (he : Ficha k z a g x p)
    (hh : h=130+4*j) (hq : 9^j*w=z+2^k*q) :
    iterar (h+k) (x+2^h*(3^p*w))=a+3^g*q := by
  obtain ⟨hx,hu,ha,hg⟩ := he
  have hv := girar_dos hu hx (3^p*w) j
  rw [hh,sumar (130+4*j),hv,←sumar,Nat.mul_assoc (3^p) w,Nat.mul_comm w,hq,
    Nat.mul_add (3^p),Nat.mul_left_comm (3^p) (2^k),Nat.mul_add (2^130),←Nat.add_assoc,
    ←Nat.mul_assoc (2^130) (2^k),←Nat.pow_add,trasladar,ha,←Nat.mul_assoc,←Nat.pow_add,hg]

theorem certificado {k z a g h j w : Nat} {x p : Nat → Nat} {b : Nat}
    (hf : ∀ i : Fin b, Ficha k z a g (x (i.val+1)) (p (i.val+1)))
    (hh : h=130+4*j) (hz : 9^j*w%2^k=z) (i : Nat) (hi : 1≤i) (hu : i≤b) :
    iterar (h+k) (x i+2^h*(3^(p i)*w))=a+3^g*(9^j*w/2^k) := by
  have ht := hf ⟨i-1,by omega⟩
  simp only [Nat.sub_add_cancel hi] at ht
  apply levantar_ficha ht hh
  rw [←hz,Nat.mod_add_div]

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem residuo_mul {m j w u z : Nat} (hu : w%m=u)
    (hz : Retiro.potencia m j*u%m=z) : 9^j*w%m=z := by
  rw [Nat.mul_mod,hu,←Retiro.potencia_mod,hz]

theorem comun {k z a g h j w v : Nat} {x p : Nat → Nat} {b : Nat}
    (hf : ∀ i : Fin b, Ficha k z a g (x (i.val+1)) (p (i.val+1)))
    (hh : h=130+4*j) (hv : w%2^k=v) (hz : Retiro.potencia (2^k) j*v%2^k=z)
    (i : Nat) (hi : 1≤i) (hu : i≤b) :
    iterar (h+k) (x 1+2^h*(3^(p 1)*w))=iterar (h+k) (x i+2^h*(3^(p i)*w)) := by
  have he := certificado hf hh (residuo_mul hv hz)
  exact (he 1 (by decide) (by omega)).trans (he i hi hu).symm

theorem ventana_simple {k z a g h j b : Nat}
    (hf : ∀ i : Fin b, Ficha k z a g (i.val+1) 0)
    (hh : h=130+4*j) (hl : h.log2=k) (hv : 1%2^k=1)
    (hz : Retiro.potencia (2^k) j*1%2^k=z) : Ventana b h := by
  intro i hi hu
  have he := comun (x:=fun n => n) (p:=fun _ => 0) hf hh hv hz i hi hu
  rw [hl,Nat.add_comm _ 1,Nat.add_comm (2^h) i]
  simpa only [Nat.pow_zero,Nat.mul_one] using he

theorem treinta_dos : Ventana 32 46801538 := by
  have hf : ∀ i : Fin 32,
      Ficha 25 17052673 309126813043245874215575724526162610 75 (i.val+1) 0 := by decide +kernel
  exact ventana_simple (j:=11700352) hf (by decide) ((Nat.log2_eq_iff (by decide)).mpr
    (by decide +kernel)) (by decide) (by decide +kernel)

def reducido : Nat → Nat
  | 0 => 1
  | s+1 =>
    let u := reducido s
    (u+2^(s+2)*(u*u))%2^19

theorem reducir (s : Nat) : FijoP.Q s 1%2^19=reducido s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [FijoP.subir,reducido,←ih]
    generalize FijoP.Q s 1 = v
    conv => rhs; rw [Nat.add_mod,Nat.mod_mod,Nat.mul_mod]
    conv => lhs; rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod v v]

theorem pequeno {h : Nat} (hh : 20≤h) :
    cociente h%2^19=309821 := by
  unfold cociente
  rw [show h-3=17+(h-20) by omega,FijoP.fijo (s:=17) (k:=19) (by decide),reducir]
  decide +kernel

theorem ventana_serie {z a g h j b : Nat}
    (hf : ∀ i : Fin b, Ficha 19 z a g (Z (i.val+1)) (i.val+1))
    (hh : h=130+4*j) (hl : h.log2=19)
    (hz : Retiro.potencia (2^19) j*309821%2^19=z) : VentanaZ b h := by
  intro i hi hu
  rw [subir_z (by omega),subir_z (by omega),hl]
  exact comun (x:=Z) (p:=fun i => i) hf hh (pequeno (by omega)) hz i hi hu

theorem diez : VentanaZ 10 654286 := by
  have hf : ∀ i : Fin 10,
      Ficha 19 114229 397577515947584940462297722584876490 76 (Z (i.val+1)) (i.val+1) := by
    decide +kernel
  exact ventana_serie (j:=163539) hf (by decide) ((Nat.log2_eq_iff (by decide)).mpr
    (by decide +kernel)) (by decide +kernel)

#print axioms levantar_ficha
#print axioms treinta_dos
#print axioms diez
end VerticePotencia
