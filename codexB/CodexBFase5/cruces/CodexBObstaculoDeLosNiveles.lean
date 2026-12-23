import CodexBTablaDeLosObstaculos
import CodexBEnlaceDeLosNiveles

/- Codex B · La desigualdad de los niveles es necesaria incluso si
   se permite cualquier sufijo y sólo se exige que el destino
   sea mínimo en la ventana de 16. -/
namespace CodexBObstaculoDeLosNiveles
open Salidas (T iterar)
open Reinicios (alzar peso)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro)
open CodexBEncuentroDieciseis (viajero minima cierto)
open CodexBRedAmpliada (via)
open CodexBUnResiduoPorSalida (indice)
open CodexBCincoNiveles (nivel once huella recibida fase admite bloqueo)
open CodexBTablaDeLosObstaculos (columnas fila visita paso revisa testigos todos lista comprueba)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBEnlaceDeLosNiveles (sexta)
open CodexBUnaFlechaImposible (sufijo)
open CodexBUltimoBrazo (V)
open CodexBSeparacionDeOnce (posible)
open CodexBOncePasosDeV (sirve)
open CodexBTablaDeOnce (opciones)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxHeartbeats 1300000
variable {x y z r s g j : ℕ}

theorem alcanza (p : Padre r) (l : j≤7) (e : visita z j r=true) (n : ℕ) :
    ∃ v, viajero v ∧ iterar j (z+2^7*3^10*n)=iterar 16 v := by
  rw [visita,decide_eq_true_eq] at e
  let a := 2^(7-j)*n
  obtain ⟨d,u⟩ := pow_dvd_pow 3 e.1
  have h := Nat.mod_add_div (iterar j z) (3^(2+peso 16 r))
  rw [e.2] at h
  refine ⟨_,via (dentro p (iterar j z/3^(2+peso 16 r)+d*a)),?_⟩
  rw [show z+2^7*3^10*n=z+2^j*(3^10*a) by
    unfold a;rw [mul_left_comm (3^10),←mul_assoc (2^j),←pow_add,Nat.add_sub_of_le l];ring,
    (alzar _ _ _).1,indice,mul_add (3^(2+_)),←add_assoc,h,←mul_assoc,←mul_assoc,
    mul_comm (3^peso j z),←pow_add,u]
  unfold a;ring

theorem copia (a : x%59049=huella g) : ∃ n, x=fila g (x%128)+2^7*3^10*n := by
  refine ⟨x/59049/128,?_⟩
  have h := Nat.mod_add_div x 59049
  have u := Nat.mod_add_div (x/59049) 128
  have w : x/59049%128=(x%128+128-huella g%128)*25%128 := by omega
  unfold fila
  omega

theorem corta (p : viajero x) (h : minima x) (a : x%59049=huella g)
    (b : g<81) (d : once g=true) : (x+1)%2^(nivel g+2)=0 := by
  have u : x%128∈columnas := by
    have t := of_decide_eq_true (List.all_eq_true.mp todos _ p)
    rwa [Nat.mod_mod_of_dvd _ (by decide : 128∣589824)] at t
  have c := List.all_eq_true.mp comprueba _ (List.mem_range.mpr b)
  rw [revisa,d,Bool.not_true,Bool.false_or] at c
  have f := List.all_eq_true.mp c _ u
  have k := CodexBCincoNiveles.cota g
  rw [paso,Bool.or_eq_true,decide_eq_true_eq] at f
  rcases f with t|t
  · have v : 2^(nivel g+2)∣128 := pow_dvd_pow 2 (by omega : nivel g+2≤7)
    exact Eq.trans (show (x+1) ≡ x%128+1 [MOD 2^(nivel g+2)] from
      ((Nat.mod_modEq _ _).symm.add_right 1).of_dvd v) t
  obtain ⟨r,m,w⟩ := List.any_eq_true.mp t
  have q : r∈QuinceMenos.pendientes := of_decide_eq_true (List.all_eq_true.mp lista _ m)
  obtain ⟨n,e⟩ := copia a
  obtain ⟨v,i,l⟩ := alcanza q (by omega) w n
  rw [←e] at l
  exact (cierto h v (CodexBAccesoCita.entrada.mpr ⟨p,i,_,by omega,l⟩)).elim

theorem necesario (a : En r y) (b : En s x) (p : Cruce y x) (h : minima x) : admite r s := by
  by_cases e : s%9=6
  case neg => exact CodexBCincoNiveles.libre e
  by_cases w : peso 16 r=11
  case neg => exact CodexBCincoNiveles.alto w
  obtain ⟨q,u,v⟩ := (CodexBTodasLasSalidas.iff a b).mp p
  rw [w,show V s%27=3*6+1 by unfold V;omega] at u
  have m : q∈opciones 11 6 := List.mem_filter.mpr ⟨List.mem_range.mpr u.1,decide_eq_true u⟩
  rw [CodexBUnaFlechaImposible.datos.2.2.2.2,List.mem_singleton] at m
  rw [m] at v
  have d : once (iterar 16 r%81)=true := by
    rw [once,Nat.mod_mod];exact posible a.1 w
  have t := corta p.menor h (sexta v) (Nat.mod_lt _ (by decide)) d
  rw [fase] at t
  rw [admite,bloqueo,ite_eq_left w]
  exact (recibida b e (CodexBCincoNiveles.cota _)).mpr t

end CodexBObstaculoDeLosNiveles
#print axioms CodexBObstaculoDeLosNiveles.alcanza
#print axioms CodexBObstaculoDeLosNiveles.corta
#print axioms CodexBObstaculoDeLosNiveles.necesario
