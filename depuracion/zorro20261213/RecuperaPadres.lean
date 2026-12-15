/- Garantía por padre. En los últimos 25 se suman cuatro visitas de un paso. -/
import FraccionPadres
import RecuperaFraccion
namespace RamaImpar.EnlacePrevio
open Salidas Reinicios Fraccion
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
attribute [local irreducible] peso iterar T

def visita1 (n h : Nat) : Bool :=
  let x := iterar h n
  let m := (2*x-1)/3
  decide (2^h≤3^peso h n ∧ peso h n=16 ∧ 0<m ∧ m<n ∧ iterar 1 m=x ∧
    peso 1 m≤peso h n+2 ∧ 2^1*3^(peso h n+2-peso 1 m)≤9*2^h)

def breves (n h : Nat) : Nat → Nat
  | 0 => if visita1 n h then 1 else 0
  | d+1 => if 2^h≤3^peso h n then
      breves n (h+1) d + breves (n+9*2^h) (h+1) d else 0

theorem sumaBreves (n h d k : Nat) :
    breves n h d * vivas (h+d) 16 k ≤ enlazadas n h (k+d) := by
  induction d generalizing n h with
  | zero =>
    rw [breves]
    split
    · rename_i u
      obtain ⟨b,w,p,l,a,f,c⟩ := of_decide_eq_true u
      have v : Directa n h := daDirecta ⟨_,1,p,l,a,f,c⟩
      rw [Nat.one_mul,Nat.add_zero,Nat.add_zero,coincide (by omega) v,w]
      exact Nat.le_refl _
    · simp
  | succ d ih =>
    rw [breves,←Nat.add_assoc k,show h+(d+1)=h+1+d by omega]
    conv => rhs; rw [enlazadas]
    split
    · rw [Nat.add_mul]
      exact Nat.add_le_add (ih _ _) (ih _ _)
    · simp

theorem factor {h w g v d N : Nat} (a : 2^(d+80)≤N*toca h w g v 80) (k : Nat) :
    vivas h w (k+d) ≤ N*vivas g v k := by
  apply Nat.le_trans (quita _ _ _ _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=80))
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm 80,←Nat.mul_assoc,Nat.mul_comm (2^80) N,
      Nat.mul_assoc N]
  apply Nat.le_trans (Nat.mul_le_mul_right _ a)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (recupera _ _ _ _ _ _)

theorem cuatro {r : Nat} (w : peso 16 r=15) (a : 4≤breves r 16 9) (k : Nat) :
    vivas 16 (peso 16 r) (k+9) ≤ 63159*enlazadas r 16 (k+9) := by
  have b := Nat.le_trans (Nat.mul_le_mul_right _ a) (sumaBreves r 16 9 k)
  rw [w]
  apply Nat.le_trans (factor (g:=25) (v:=16) (N:=63159*4) (by decide +kernel) k)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ b

def formas : List (Nat × Nat × Nat) := [
  (11, 17, 11), (11, 19, 12), (12, 17, 12), (12, 18, 12),
  (12, 19, 12), (12, 19, 13), (12, 20, 13), (12, 22, 14),
  (13, 17, 13), (13, 18, 13), (13, 20, 13), (13, 20, 14),
  (13, 21, 14), (13, 22, 14), (14, 17, 14), (14, 18, 14),
  (14, 21, 14), (14, 21, 15), (14, 22, 14), (14, 22, 15),
  (14, 23, 15), (14, 23, 16), (15, 17, 15), (15, 18, 15),
  (15, 22, 16), (15, 24, 16), (15, 24, 17), (16, 18, 16)]

def acepta (u : Nat × Nat × Nat) : Bool :=
  decide (2^(u.2.1-16+80)≤63159*toca 16 u.1 u.2.1 u.2.2 80)

theorem aceptadas : formas.all acepta=true := by decide +kernel

def control (f : Fila) : Bool :=
  if f.H=25 then decide (peso 16 f.r=15 ∧ 4≤breves f.r 16 9)
  else decide ((peso 16 f.r,f.H,peso f.H f.n)∈formas)

theorem porForma {f : Fila} (v : vale f=true) (c : cabe22 f=true)
    (t : control f=true) (L : Nat) (l : 9≤L) :
    vivas 16 (peso 16 f.r) L ≤ 63159*enlazadas f.r 16 L := by
  unfold control at t
  split at t
  · obtain ⟨w,a⟩ := of_decide_eq_true t
    simpa only [Nat.sub_add_cancel l] using cuatro w a (L-9)
  have z := of_decide_eq_true (List.all_eq_true.mp aceptadas _ (of_decide_eq_true t))
  change 2^(f.H-16+80)≤63159*toca 16 (peso 16 f.r) f.H (peso f.H f.n) 80 at z
  obtain ⟨r,p,b,h,x,w,o,e⟩ := of_decide_eq_true v
  obtain ⟨a,y,_⟩ := of_decide_eq_true c
  obtain ⟨d,u⟩ := Nat.exists_eq_add_of_le a
  let i := f.n/589824
  have n : f.r+9*2^16*i=f.n := by
    change f.r+589824*(f.n/589824)=f.n
    rw [←r,Nat.mod_add_div]
  have m : i<2^d := by
    rw [u,Nat.pow_add,←Nat.mul_assoc] at y
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm]; exact y)
  have s : ∀ j, j≤d → 2^(16+j)≤3^peso (16+j) (f.r+9*2^16*i) := by
    intro j q
    rw [n]
    have t := (Vigentes.lee e (16+j) (by omega) (by omega)).1
    rw [Nat.mul_one,Nat.mul_one] at t
    omega
  have g : Directa (f.r+9*2^16*i) (16+d) := by
    rw [n,←u]
    exact daDirecta ⟨f.m,f.j,p,b,x,w,o⟩
  rw [u,Nat.add_sub_cancel_left,←n] at z
  have B := rama m s (L-d)
  rw [coincide (by rw [n]; omega) g] at B
  have C := Nat.le_trans (factor z (L-d)) (Nat.mul_le_mul_left _ B)
  rwa [show L-d+d=L by omega] at C

#print axioms aceptadas
#print axioms porForma

-- Verificar por lotes para acotar el uso de memoria del núcleo.
theorem loteControl0 : lote0.all control=true := by decide +kernel
theorem loteControl40 : lote40.all control=true := by decide +kernel
theorem loteControl80 : lote80.all control=true := by decide +kernel
theorem loteControl120 : lote120.all control=true := by decide +kernel
theorem loteControl160 : lote160.all control=true := by decide +kernel
theorem loteControl200 : lote200.all control=true := by decide +kernel
theorem loteControl240 : lote240.all control=true := by decide +kernel
theorem loteControl280 : lote280.all control=true := by decide +kernel
theorem loteControl320 : lote320.all control=true := by decide +kernel
theorem loteControl360 : lote360.all control=true := by decide +kernel
theorem loteControl400 : lote400.all control=true := by decide +kernel
theorem loteControl440 : lote440.all control=true := by decide +kernel
theorem loteControl480 : lote480.all control=true := by decide +kernel
theorem loteControl520 : lote520.all control=true := by decide +kernel
theorem loteControl560 : lote560.all control=true := by decide +kernel
theorem loteControl600 : lote600.all control=true := by decide +kernel
theorem loteControl640 : lote640.all control=true := by decide +kernel
theorem loteControl680 : lote680.all control=true := by decide +kernel
theorem loteControl720 : lote720.all control=true := by decide +kernel
theorem loteControl760 : lote760.all control=true := by decide +kernel
theorem loteControl800 : lote800.all control=true := by decide +kernel
theorem loteControl840 : lote840.all control=true := by decide +kernel
theorem loteControl880 : lote880.all control=true := by decide +kernel
theorem loteControl920 : lote920.all control=true := by decide +kernel
theorem loteControl960 : lote960.all control=true := by decide +kernel
theorem loteControl1000 : lote1000.all control=true := by decide +kernel
theorem loteControl1040 : lote1040.all control=true := by decide +kernel
theorem loteControl1080 : lote1080.all control=true := by decide +kernel
theorem loteControl1120 : lote1120.all control=true := by decide +kernel
theorem loteControl1160 : lote1160.all control=true := by decide +kernel
theorem loteControl1200 : lote1200.all control=true := by decide +kernel
theorem loteControl1240 : lote1240.all control=true := by decide +kernel
theorem loteControl1280 : lote1280.all control=true := by decide +kernel
theorem loteControl1320 : lote1320.all control=true := by decide +kernel
theorem loteControl1360 : lote1360.all control=true := by decide +kernel
theorem loteControl1400 : lote1400.all control=true := by decide +kernel
theorem loteControl1440 : lote1440.all control=true := by decide +kernel
theorem loteControl1480 : lote1480.all control=true := by decide +kernel
theorem loteControl1520 : lote1520.all control=true := by decide +kernel
theorem loteControl1560 : lote1560.all control=true := by decide +kernel
theorem loteControl1600 : lote1600.all control=true := by decide +kernel
theorem loteControl1640 : lote1640.all control=true := by decide +kernel
theorem loteControl1680 : lote1680.all control=true := by decide +kernel
theorem loteControl1720 : lote1720.all control=true := by decide +kernel
theorem loteControl1760 : lote1760.all control=true := by decide +kernel
theorem loteControl1800 : lote1800.all control=true := by decide +kernel
theorem loteControl1840 : lote1840.all control=true := by decide +kernel
theorem loteControl1880 : lote1880.all control=true := by decide +kernel
theorem loteControl1920 : lote1920.all control=true := by decide +kernel
theorem loteControl1960 : lote1960.all control=true := by decide +kernel
theorem loteControl2000 : lote2000.all control=true := by decide +kernel
theorem loteControl2040 : lote2040.all control=true := by decide +kernel
theorem loteControl2080 : lote2080.all control=true := by decide +kernel
theorem loteControl2120 : lote2120.all control=true := by decide +kernel
theorem loteControl2160 : lote2160.all control=true := by decide +kernel
theorem loteControl2200 : lote2200.all control=true := by decide +kernel
theorem loteControl2240 : lote2240.all control=true := by decide +kernel
theorem loteControl2280 : lote2280.all control=true := by decide +kernel
theorem loteControl2320 : lote2320.all control=true := by decide +kernel
theorem loteControl2360 : lote2360.all control=true := by decide +kernel
theorem loteControl2400 : lote2400.all control=true := by decide +kernel
theorem loteControl2440 : lote2440.all control=true := by decide +kernel
theorem loteControl2480 : lote2480.all control=true := by decide +kernel
theorem loteControl2520 : lote2520.all control=true := by decide +kernel
theorem loteControl2560 : lote2560.all control=true := by decide +kernel
theorem loteControl2600 : lote2600.all control=true := by decide +kernel
theorem loteControl2640 : lote2640.all control=true := by decide +kernel
theorem loteControl2680 : lote2680.all control=true := by decide +kernel
theorem loteControl2720 : lote2720.all control=true := by decide +kernel
theorem loteControl2760 : lote2760.all control=true := by decide +kernel
theorem loteControl2800 : lote2800.all control=true := by decide +kernel
theorem loteControl2840 : lote2840.all control=true := by decide +kernel
theorem loteControl2880 : lote2880.all control=true := by decide +kernel
theorem loteControl2920 : lote2920.all control=true := by decide +kernel
theorem loteControl2960 : lote2960.all control=true := by decide +kernel
theorem loteControl3000 : lote3000.all control=true := by decide +kernel
theorem loteControl3040 : lote3040.all control=true := by decide +kernel
theorem loteControl3080 : lote3080.all control=true := by decide +kernel
theorem loteControl3120 : lote3120.all control=true := by decide +kernel
theorem loteControl3160 : lote3160.all control=true := by decide +kernel
theorem loteControl3200 : lote3200.all control=true := by decide +kernel
theorem loteControl3240 : lote3240.all control=true := by decide +kernel
theorem loteControl3280 : lote3280.all control=true := by decide +kernel
theorem loteControl3320 : lote3320.all control=true := by decide +kernel
theorem loteControl3360 : lote3360.all control=true := by decide +kernel
theorem loteControl3400 : lote3400.all control=true := by decide +kernel
theorem loteControl3440 : lote3440.all control=true := by decide +kernel
theorem loteControl3480 : lote3480.all control=true := by decide +kernel
theorem loteControl3520 : lote3520.all control=true := by decide +kernel
theorem loteControl3560 : lote3560.all control=true := by decide +kernel
theorem loteControl3600 : lote3600.all control=true := by decide +kernel
theorem loteControl3640 : lote3640.all control=true := by decide +kernel
theorem loteControl3680 : lote3680.all control=true := by decide +kernel
theorem loteControl3720 : lote3720.all control=true := by decide +kernel
theorem loteControl3760 : lote3760.all control=true := by decide +kernel
theorem loteControl3800 : lote3800.all control=true := by decide +kernel
theorem loteControl3840 : lote3840.all control=true := by decide +kernel
theorem loteControl3880 : lote3880.all control=true := by decide +kernel
theorem loteControl3920 : lote3920.all control=true := by decide +kernel
theorem loteControl3960 : lote3960.all control=true := by decide +kernel
theorem loteControl4000 : lote4000.all control=true := by decide +kernel
theorem loteControl4040 : lote4040.all control=true := by decide +kernel
theorem loteControl4080 : lote4080.all control=true := by decide +kernel
theorem loteControl4120 : lote4120.all control=true := by decide +kernel
theorem loteControl4160 : lote4160.all control=true := by decide +kernel
theorem loteControl4200 : lote4200.all control=true := by decide +kernel
theorem loteControl4240 : lote4240.all control=true := by decide +kernel
theorem loteControl4280 : lote4280.all control=true := by decide +kernel
theorem loteControl4320 : lote4320.all control=true := by decide +kernel
theorem loteControl4360 : lote4360.all control=true := by decide +kernel
theorem loteControl4400 : lote4400.all control=true := by decide +kernel
theorem loteControl4440 : lote4440.all control=true := by decide +kernel
theorem loteControl4480 : lote4480.all control=true := by decide +kernel
theorem loteControl4520 : lote4520.all control=true := by decide +kernel
theorem loteControl4560 : lote4560.all control=true := by decide +kernel
theorem loteControl4600 : lote4600.all control=true := by decide +kernel
theorem loteControl4640 : lote4640.all control=true := by decide +kernel
theorem loteControl4680 : lote4680.all control=true := by decide +kernel
theorem loteControl4720 : lote4720.all control=true := by decide +kernel
theorem loteControl4760 : lote4760.all control=true := by decide +kernel
theorem loteControl4800 : lote4800.all control=true := by decide +kernel
theorem loteControl4840 : lote4840.all control=true := by decide +kernel
theorem loteControl4880 : lote4880.all control=true := by decide +kernel
theorem loteControl4920 : lote4920.all control=true := by decide +kernel
theorem loteControl4960 : lote4960.all control=true := by decide +kernel
theorem loteControl5000 : lote5000.all control=true := by decide +kernel
theorem loteControl5040 : lote5040.all control=true := by decide +kernel
theorem loteControl5080 : lote5080.all control=true := by decide +kernel
theorem loteControl5120 : lote5120.all control=true := by decide +kernel
theorem loteControl5160 : lote5160.all control=true := by decide +kernel
theorem loteControl5200 : lote5200.all control=true := by decide +kernel
theorem loteControl5240 : lote5240.all control=true := by decide +kernel
theorem loteControl5280 : lote5280.all control=true := by decide +kernel
theorem loteControl5320 : lote5320.all control=true := by decide +kernel
theorem loteControl5360 : lote5360.all control=true := by decide +kernel
theorem loteControl5400 : lote5400.all control=true := by decide +kernel
theorem loteControl5440 : lote5440.all control=true := by decide +kernel
theorem loteControl5480 : lote5480.all control=true := by decide +kernel
theorem loteControl5520 : lote5520.all control=true := by decide +kernel
theorem loteControl5560 : lote5560.all control=true := by decide +kernel
theorem loteControl5600 : lote5600.all control=true := by decide +kernel
theorem loteControl5640 : lote5640.all control=true := by decide +kernel
theorem loteControl5680 : lote5680.all control=true := by decide +kernel
theorem loteControl5720 : lote5720.all control=true := by decide +kernel
theorem loteControl5760 : lote5760.all control=true := by decide +kernel
theorem loteControl5800 : lote5800.all control=true := by decide +kernel
theorem loteControl5840 : lote5840.all control=true := by decide +kernel
theorem loteControl5880 : lote5880.all control=true := by decide +kernel
theorem loteControl5920 : lote5920.all control=true := by decide +kernel
theorem loteControl5960 : lote5960.all control=true := by decide +kernel
theorem loteControl6000 : lote6000.all control=true := by decide +kernel
theorem loteControl6040 : lote6040.all control=true := by decide +kernel
theorem loteControl6080 : lote6080.all control=true := by decide +kernel
theorem loteControl6120 : lote6120.all control=true := by decide +kernel
theorem loteControl6160 : lote6160.all control=true := by decide +kernel
theorem loteControl6200 : lote6200.all control=true := by decide +kernel
theorem loteControl6240 : lote6240.all control=true := by decide +kernel
theorem loteControl6280 : lote6280.all control=true := by decide +kernel
theorem loteControl6320 : lote6320.all control=true := by decide +kernel
theorem loteControl6360 : lote6360.all control=true := by decide +kernel
theorem loteControl6400 : lote6400.all control=true := by decide +kernel
theorem loteControl6440 : lote6440.all control=true := by decide +kernel
theorem loteControl6480 : lote6480.all control=true := by decide +kernel
theorem loteControl6520 : lote6520.all control=true := by decide +kernel
theorem loteControl6560 : lote6560.all control=true := by decide +kernel
theorem loteControl6600 : lote6600.all control=true := by decide +kernel
theorem loteControl6640 : lote6640.all control=true := by decide +kernel
theorem loteControl6680 : lote6680.all control=true := by decide +kernel
theorem loteControl6720 : lote6720.all control=true := by decide +kernel
theorem loteControl6760 : lote6760.all control=true := by decide +kernel

theorem controles : filas.all control=true := by
  simp only [filas,List.all_append,Bool.true_and,
    loteControl0,loteControl40,loteControl80,loteControl120,loteControl160,loteControl200,loteControl240,loteControl280,
    loteControl320,loteControl360,loteControl400,loteControl440,loteControl480,loteControl520,loteControl560,loteControl600,
    loteControl640,loteControl680,loteControl720,loteControl760,loteControl800,loteControl840,loteControl880,loteControl920,
    loteControl960,loteControl1000,loteControl1040,loteControl1080,loteControl1120,loteControl1160,loteControl1200,loteControl1240,
    loteControl1280,loteControl1320,loteControl1360,loteControl1400,loteControl1440,loteControl1480,loteControl1520,loteControl1560,
    loteControl1600,loteControl1640,loteControl1680,loteControl1720,loteControl1760,loteControl1800,loteControl1840,loteControl1880,
    loteControl1920,loteControl1960,loteControl2000,loteControl2040,loteControl2080,loteControl2120,loteControl2160,loteControl2200,
    loteControl2240,loteControl2280,loteControl2320,loteControl2360,loteControl2400,loteControl2440,loteControl2480,loteControl2520,
    loteControl2560,loteControl2600,loteControl2640,loteControl2680,loteControl2720,loteControl2760,loteControl2800,loteControl2840,
    loteControl2880,loteControl2920,loteControl2960,loteControl3000,loteControl3040,loteControl3080,loteControl3120,loteControl3160,
    loteControl3200,loteControl3240,loteControl3280,loteControl3320,loteControl3360,loteControl3400,loteControl3440,loteControl3480,
    loteControl3520,loteControl3560,loteControl3600,loteControl3640,loteControl3680,loteControl3720,loteControl3760,loteControl3800,
    loteControl3840,loteControl3880,loteControl3920,loteControl3960,loteControl4000,loteControl4040,loteControl4080,loteControl4120,
    loteControl4160,loteControl4200,loteControl4240,loteControl4280,loteControl4320,loteControl4360,loteControl4400,loteControl4440,
    loteControl4480,loteControl4520,loteControl4560,loteControl4600,loteControl4640,loteControl4680,loteControl4720,loteControl4760,
    loteControl4800,loteControl4840,loteControl4880,loteControl4920,loteControl4960,loteControl5000,loteControl5040,loteControl5080,
    loteControl5120,loteControl5160,loteControl5200,loteControl5240,loteControl5280,loteControl5320,loteControl5360,loteControl5400,
    loteControl5440,loteControl5480,loteControl5520,loteControl5560,loteControl5600,loteControl5640,loteControl5680,loteControl5720,
    loteControl5760,loteControl5800,loteControl5840,loteControl5880,loteControl5920,loteControl5960,loteControl6000,loteControl6040,
    loteControl6080,loteControl6120,loteControl6160,loteControl6200,loteControl6240,loteControl6280,loteControl6320,loteControl6360,
    loteControl6400,loteControl6440,loteControl6480,loteControl6520,loteControl6560,loteControl6600,loteControl6640,loteControl6680,
    loteControl6720,loteControl6760]

theorem porPadre {r : Nat} (p : r∈QuinceMenos.pendientes) (L : Nat) (l : 9≤L) :
    vivas 16 (peso 16 r) L ≤ 63159*enlazadas r 16 L := by
  rw [←lista] at p
  obtain ⟨f,v,u⟩ := List.mem_map.mp p
  rw [←u]
  exact porForma (List.all_eq_true.mp prueba f v) (List.all_eq_true.mp recuperan f v)
    (List.all_eq_true.mp controles f v) L l

#print axioms controles
#print axioms porPadre
end RamaImpar.EnlacePrevio
