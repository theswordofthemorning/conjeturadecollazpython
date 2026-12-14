/- Prueba de fuego para los imitadores. El reloj de salida es A. -/
import TransporteOnce

namespace Fuego
open Salidas TresUnos SieteRelojes

def U (h : Nat) : Nat := if h%2=0 then h/2 else (3*h-1)/2

def huella : Nat → Nat → Nat × Nat
  | 0,h => (h,0)
  | e+1,h =>
    let z := huella e (U h)
    (z.1,z.2+h%2)

theorem imitar (e h x t : Nat) (hx : x+h=2^e*t) :
    iterar e x+(huella e h).1=3^(huella e h).2*t := by
  induction e generalizing h x t with
  | zero => simpa [iterar,huella] using hx
  | succ e ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hx
    have he : T x+U h=2^e*(3^(h%2)*t) := by
      rw [Nat.mul_left_comm (2^e)]
      unfold T U
      rcases (show h%2=0 ∨ h%2=1 by omega) with hh|hh <;> rw [hh] <;> split <;> simp <;> omega
    rw [iterar,huella]
    simp only [Nat.pow_add,Nat.mul_assoc]
    exact ih _ _ _ he

def Datos (e h b s : Nat) := ∀ x t : Nat, x+h=2^e*t → iterar e x+b=3^s*t

theorem datos {e h b s : Nat} (hp : huella e h=(b,s)) : Datos e h b s := by
  intro x t hx
  simpa [hp] using imitar e h x t hx

theorem componer {e h b s f c p : Nat} (a : Datos e h b s) (g : Datos f b c p) :
    Datos (e+f) h c (s+p) := by
  intro x t hx
  rw [Nat.pow_add,Nat.mul_assoc] at hx
  have ha := a _ _ hx
  rw [Nat.mul_left_comm] at ha
  rw [sumar,g _ _ ha,Nat.pow_add,Nat.mul_left_comm,Nat.mul_assoc]

theorem repetir {e h b s f p : Nat} (a : Datos e h b s) (g : Datos f b b p)
    (n : Nat) : Datos (e+f*n) h b (s+p*n) := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact componer ih g

theorem visitante {e h b s d z x t : Nat} (a : Datos e z b s)
    (hd : 4*z=9^d*(4*h-1)+1) (hh : 0<h) (hx : x+h=2^e*t) :
    iterar e (destino x d)+b=3^(s+2*d)*t := by
  have hv : destino x d+z=2^e*(9^d*t) := by
    have hr := escala x d
    have hp := congrArg (9^d * ·) (show 4*x+1+(4*h-1)=4*(2^e*t) by omega)
    rw [Nat.mul_add,Nat.mul_left_comm (9^d) 4,Nat.mul_left_comm (9^d) (2^e)] at hp
    omega
  rw [a _ _ hv,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]

#print axioms imitar
#print axioms visitante

structure Ficha where
  h : Nat
  d : Nat
  e : Nat
  f : Nat
  p : Nat
  z : Nat
  a : Nat
  b : Nat
  s : Nat
  g : Nat
  r : Nat
  l : Nat
  v : Nat

def Valida (c : Ficha) := let x := 3^c.g*c.v-c.a
                           let y := 3^c.r*c.v-c.b
                           0<c.h ∧ 1≤c.d ∧ c.d≤7 ∧ 4*c.z=9^c.d*(4*c.h-1)+1 ∧
                           huella c.e c.h=(c.a,c.s+c.g) ∧
                           huella c.e c.z=(c.b,c.s+c.r-2*c.d) ∧ 2*c.d≤c.s+c.r ∧
                           huella c.f c.a=(c.a,c.p) ∧ huella c.f c.b=(c.b,c.p) ∧
                           c.a<3^c.g*c.v ∧ c.b<3^c.r*c.v ∧
                           iterar c.l x=iterar c.l y ∧ peso c.l x+c.g=peso c.l y+c.r

instance (c : Ficha) : Decidable (Valida c) := by unfold Valida; infer_instance

theorem aplicar {c : Ficha} (hc : Valida c) (n x t m : Nat)
    (hx : x+c.h=2^(c.e+c.f*n)*t) (ht : 3^(c.s+c.p*n)*t=c.v+2^c.l*m) :
    iterar (c.e+c.f*n+c.l) x=iterar (c.e+c.f*n+c.l) (destino x c.d) := by
  obtain ⟨hh,_,_,hd,ha,hb,hs,hf,hg,hc1,hc2,he,hw⟩ := hc
  have hi := repetir (datos ha) (datos hf) n _ _ hx
  have hj := visitante (d:=c.d) (repetir (datos hb) (datos hg) n) hd hh hx
  rw [show c.s+c.g+c.p*n=c.g+(c.s+c.p*n) by omega,Nat.pow_add,Nat.mul_assoc,ht,
      Nat.mul_add,Nat.mul_left_comm _ (2^c.l)] at hi
  rw [show c.s+c.r-2*c.d+c.p*n+2*c.d=c.r+(c.s+c.p*n) by omega,Nat.pow_add,Nat.mul_assoc,ht,
      Nat.mul_add,Nat.mul_left_comm _ (2^c.l)] at hj
  rw [sumar, sumar (c.e+c.f*n) c.l (destino x c.d),
    show iterar (c.e+c.f*n) x=3^c.g*c.v-c.a+2^c.l*(3^c.g*m) by omega,
    show iterar (c.e+c.f*n) (destino x c.d)=3^c.r*c.v-c.b+2^c.l*(3^c.r*m) by omega,
    trasladar,trasladar,he,←Nat.mul_assoc,←Nat.pow_add,hw,Nat.pow_add,Nat.mul_assoc]

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem excepcion37 (x t : Nat) (h : x+37=2^8*t) :
    iterar 8 x=iterar 8 (destino x 1) := by
  have ha := datos (show huella 8 37=(34,5) by decide) x t h
  have hb := visitante (d:=1) (datos (show huella 8 331=(34,3) by decide))
    (by decide) (by decide) h
  exact Nat.add_right_cancel (ha.trans hb.symm)

theorem excepcion82 (x t : Nat) (h : x+82=2^6*t) :
    iterar 6 x=iterar 6 (destino x 1) := by
  have ha := datos (show huella 6 82=(34,3) by decide) x t h
  have hb := visitante (d:=1) (datos (show huella 6 736=(34,1) by decide))
    (by decide) (by decide) h
  exact Nat.add_right_cancel (ha.trans hb.symm)

#print axioms excepcion37
#print axioms excepcion82
#print axioms aplicar

def fichas : List Ficha := [
  ⟨1,3,17,1,1,547,1,1,11,6,0,18,23913⟩,
  ⟨5,6,150,3,2,2524345,5,7,95,5,0,12,3875⟩,
  ⟨5,6,151,3,2,2524345,7,10,96,5,0,12,2461⟩,
  ⟨5,6,152,3,2,2524345,10,5,96,6,0,13,7539⟩,
  ⟨10,3,29,3,2,7108,7,7,18,1,0,6,59⟩,
  ⟨10,3,30,3,2,7108,10,10,19,1,0,8,79⟩,
  ⟨10,3,31,3,2,7108,5,5,19,1,0,6,15⟩,
  ⟨17,5,71,11,7,989071,41,61,46,0,0,7,125⟩,
  ⟨17,5,72,11,7,989071,61,91,47,0,0,9,515⟩,
  ⟨17,5,73,11,7,989071,91,136,48,0,0,10,733⟩,
  ⟨17,5,74,11,7,989071,136,68,48,1,0,10,601⟩,
  ⟨17,5,75,11,7,989071,68,34,48,1,0,9,231⟩,
  ⟨17,5,76,11,7,989071,34,17,48,1,0,8,29⟩,
  ⟨17,5,77,11,7,989071,17,25,49,0,0,6,57⟩,
  ⟨17,5,78,11,7,989071,25,37,50,0,0,8,77⟩,
  ⟨17,5,79,11,7,989071,37,55,51,0,0,8,263⟩,
  ⟨17,5,80,11,7,989071,55,82,52,0,0,11,195⟩,
  ⟨17,5,81,11,7,989071,82,41,52,1,0,9,65⟩,
  ⟨25,4,89,11,7,162385,37,61,57,0,0,9,141⟩,
  ⟨25,4,90,11,7,162385,55,91,58,0,0,9,507⟩,
  ⟨25,4,91,11,7,162385,82,136,59,0,0,13,2709⟩,
  ⟨25,4,92,11,7,162385,41,68,59,0,0,11,857⟩,
  ⟨25,4,93,11,7,162385,61,34,59,1,0,8,247⟩,
  ⟨25,4,94,11,7,162385,91,17,59,2,0,8,149⟩,
  ⟨25,4,95,11,7,162385,136,25,60,2,0,9,369⟩,
  ⟨25,4,96,11,7,162385,68,37,61,1,0,8,269⟩,
  ⟨25,4,97,11,7,162385,34,55,62,0,0,7,119⟩,
  ⟨25,4,98,11,7,162385,17,82,62,0,1,11,1581⟩,
  ⟨25,4,99,11,7,162385,25,41,63,0,0,7,105⟩,
  ⟨34,2,53,11,7,2734,136,61,34,1,0,10,753⟩,
  ⟨34,2,54,11,7,2734,68,91,35,0,0,9,389⟩,
  ⟨34,2,55,11,7,2734,34,136,35,0,1,11,1145⟩,
  ⟨34,2,56,11,7,2734,17,68,35,0,1,9,51⟩,
  ⟨34,2,57,11,7,2734,25,34,36,0,0,9,175⟩,
  ⟨34,2,58,11,7,2734,37,17,36,1,0,6,69⟩,
  ⟨34,2,59,11,7,2734,55,25,37,1,0,7,45⟩,
  ⟨34,2,60,11,7,2734,82,37,38,1,0,7,141⟩,
  ⟨34,2,61,11,7,2734,41,55,39,0,0,8,267⟩,
  ⟨34,2,62,11,7,2734,61,82,40,0,0,9,167⟩,
  ⟨34,2,63,11,7,2734,91,41,40,1,0,6,73⟩,
  ⟨41,2,35,11,7,3301,91,37,22,1,0,7,57⟩,
  ⟨41,2,36,11,7,3301,136,55,23,1,0,7,159⟩,
  ⟨41,2,37,11,7,3301,68,82,24,0,0,8,295⟩,
  ⟨41,2,38,11,7,3301,34,41,24,0,0,7,147⟩,
  ⟨41,2,39,11,7,3301,17,61,24,0,1,8,119⟩,
  ⟨41,2,40,11,7,3301,25,91,25,0,1,8,73⟩,
  ⟨41,2,41,11,7,3301,37,136,26,0,1,11,83⟩,
  ⟨41,2,42,11,7,3301,55,68,27,0,0,8,281⟩,
  ⟨41,2,43,11,7,3301,82,34,27,1,0,8,103⟩,
  ⟨41,2,44,11,7,3301,41,17,27,1,0,6,27⟩,
  ⟨41,2,45,11,7,3301,61,25,28,1,0,6,77⟩,
  ⟨55,1,22,11,7,493,55,61,14,0,0,7,81⟩,
  ⟨55,1,23,11,7,493,82,91,15,0,0,7,195⟩,
  ⟨55,1,24,11,7,493,41,136,15,0,1,10,63⟩,
  ⟨55,1,25,11,7,493,61,68,16,0,0,9,265⟩,
  ⟨55,1,26,11,7,493,91,34,16,1,0,6,87⟩,
  ⟨55,1,27,11,7,493,136,17,16,2,0,9,309⟩,
  ⟨55,1,28,11,7,493,68,25,17,1,0,5,51⟩,
  ⟨55,1,29,11,7,493,34,37,18,0,0,6,47⟩,
  ⟨55,1,30,11,7,493,17,55,18,0,1,6,29⟩,
  ⟨55,1,31,11,7,493,25,82,19,0,1,9,397⟩,
  ⟨55,1,32,11,7,493,37,41,20,0,0,5,57⟩,
  ⟨61,2,38,11,7,4921,17,61,23,0,1,8,119⟩,
  ⟨61,2,39,11,7,4921,25,91,24,0,1,8,73⟩,
  ⟨61,2,40,11,7,4921,37,136,25,0,1,11,83⟩,
  ⟨61,2,41,11,7,4921,55,68,26,0,0,8,281⟩,
  ⟨61,2,42,11,7,4921,82,34,26,1,0,8,103⟩,
  ⟨61,2,43,11,7,4921,41,17,26,1,0,6,27⟩,
  ⟨61,2,44,11,7,4921,61,25,27,1,0,6,77⟩,
  ⟨61,2,45,11,7,4921,91,37,28,1,0,7,57⟩,
  ⟨61,2,46,11,7,4921,136,55,29,1,0,7,159⟩,
  ⟨61,2,47,11,7,4921,68,82,30,0,0,8,295⟩,
  ⟨61,2,48,11,7,4921,34,41,30,0,0,7,147⟩,
  ⟨68,1,54,11,7,610,136,61,34,1,0,10,753⟩,
  ⟨68,1,55,11,7,610,68,91,35,0,0,9,389⟩,
  ⟨68,1,56,11,7,610,34,136,35,0,1,11,1145⟩,
  ⟨68,1,57,11,7,610,17,68,35,0,1,9,51⟩,
  ⟨68,1,58,11,7,610,25,34,36,0,0,9,175⟩,
  ⟨68,1,59,11,7,610,37,17,36,1,0,6,69⟩,
  ⟨68,1,60,11,7,610,55,25,37,1,0,7,45⟩,
  ⟨68,1,61,11,7,610,82,37,38,1,0,7,141⟩,
  ⟨68,1,62,11,7,610,41,55,39,0,0,8,267⟩,
  ⟨68,1,63,11,7,610,61,82,40,0,0,9,167⟩,
  ⟨68,1,64,11,7,610,91,41,40,1,0,6,73⟩,
  ⟨91,2,18,11,7,7351,55,61,11,0,0,7,81⟩,
  ⟨91,2,19,11,7,7351,82,91,12,0,0,7,195⟩,
  ⟨91,2,20,11,7,7351,41,136,12,0,1,10,63⟩,
  ⟨91,2,21,11,7,7351,61,68,13,0,0,9,265⟩,
  ⟨91,2,22,11,7,7351,91,34,13,1,0,6,87⟩,
  ⟨91,2,23,11,7,7351,136,17,13,2,0,9,309⟩,
  ⟨91,2,24,11,7,7351,68,25,14,1,0,5,51⟩,
  ⟨91,2,25,11,7,7351,34,37,15,0,0,6,47⟩,
  ⟨91,2,26,11,7,7351,17,55,15,0,1,6,29⟩,
  ⟨91,2,27,11,7,7351,25,82,16,0,1,9,397⟩,
  ⟨91,2,28,11,7,7351,37,41,17,0,0,5,57⟩,
  ⟨136,1,55,11,7,1222,136,61,34,1,0,10,753⟩,
  ⟨136,1,56,11,7,1222,68,91,35,0,0,9,389⟩,
  ⟨136,1,57,11,7,1222,34,136,35,0,1,11,1145⟩,
  ⟨136,1,58,11,7,1222,17,68,35,0,1,9,51⟩,
  ⟨136,1,59,11,7,1222,25,34,36,0,0,9,175⟩,
  ⟨136,1,60,11,7,1222,37,17,36,1,0,6,69⟩,
  ⟨136,1,61,11,7,1222,55,25,37,1,0,7,45⟩,
  ⟨136,1,62,11,7,1222,82,37,38,1,0,7,141⟩,
  ⟨136,1,63,11,7,1222,41,55,39,0,0,8,267⟩,
  ⟨136,1,64,11,7,1222,61,82,40,0,0,9,167⟩,
  ⟨136,1,65,11,7,1222,91,41,40,1,0,6,73⟩]

theorem correctas : ∀ c ∈ fichas, Valida c := by decide +kernel

theorem encuentro (c : Ficha) (hc : c ∈ fichas) (n x t m : Nat)
    (hx : x+c.h=2^(c.e+c.f*n)*t) (ht : 3^(c.s+c.p*n)*t=c.v+2^c.l*m) :
    iterar (c.e+c.f*n+c.l) x=iterar (c.e+c.f*n+c.l) (destino x c.d) :=
  aplicar (correctas c hc) n x t m hx ht

#print axioms correctas
#print axioms encuentro
end Fuego
