/- Fusión con el octavo nivel y cotas para transferir la obstrucción
   a una longitud exacta, quitando los impares iniciales de cada salida. -/
import SalidasLargas
import SalidaFamilias
import TresSitios

namespace ColaSalidas
open Salidas RamaImpar TresSitios
set_option maxHeartbeats 1600000

theorem basta {n d h q : Nat} (hn : 5≤n) (hz : 2≤2^d*q)
    (a : iterar 16 n+1=2^(8+d)*q)
    (v : Reune h 8 (3^d*q-1)) :
    Menor n (iterar (16+(8+d)+h) n) := by
  have t := a
  rw [Nat.pow_add,Nat.mul_assoc] at t
  obtain ⟨m,j,p,l,b⟩ := vecinoOcho hn hz t
  have pq : 0<q := by cases q <;> simp_all
  have : 0<3^d*q := Nat.mul_pos (Nat.pow_pos (by decide)) pq
  exact ⟨m,j+d+h,p,l,(reunion (t:=0) a b (by omega) v).symm⟩

theorem antes {n s a h D : Nat} (p : a+h≤D)
    (f : ¬Abre n (iterar (16+s+D) n)) :
    ¬Abre n (iterar (16+(s+a)+h) n) := by
  intro k
  apply f
  rw [show 16+s+D=16+(s+a)+h+(D-(a+h)) by omega, Salidas.sumar]
  exact mantiene k _

theorem recorte {h s a : Nat} (p : 256≤h) (t : 2*h≤s) (k : a<(h+31)/32) :
    let L := (h+31)/32
    let l := (h+L+1)/2
    8≤L ∧ 128≤l ∧ h+a≤2*l ∧ 2*l≤2*h ∧ 4*(s-a)≥15*l := by
  dsimp
  omega

theorem resto {L : Nat} (p : 8≤L) : 4096*L≤4^L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases q : 8≤L
    · have := ih q
      rw [Nat.pow_succ]
      omega
    · have h : L=7 := by omega
      subst L
      decide

theorem margen :
    27^4*4 < 32^4*3 ∧
    32*20000*(27^4*4)^32 < 3*(32^4*3)^32 ∧
    96000*200 < 20000^2 ∧ 2*16^2<24^2 := by decide +kernel

#print axioms basta
#print axioms antes
#print axioms recorte
#print axioms resto
#print axioms margen
end ColaSalidas
