/- Dos familias positivas sincronizan los términos 3^p t+1 y 3^p t+2. -/
import TreintaDos

namespace DosRaices
open Salidas Copa TresUnos SieteRelojes SaltoTrece CorteQ

def V (a p t : Nat) := 3^p*t+a
def F (t : Nat) := V 1 49 t

def Huella (b l d a p : Nat) :=
  iterar l (destino b d)=a ∧ peso l (destino b d)+2*d=p

instance (b l d a p : Nat) : Decidable (Huella b l d a p) := by
  unfold Huella
  infer_instance

def Fila (b l a p q : Nat) :=
  (4*b+1)%243=81 ∧ Huella b l 0 a p ∧
    ∀ d : Fin 7, Huella b l (d.val+1) 1 q

instance (b l a p q : Nat) : Decidable (Fila b l a p q) := by
  unfold Fila
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem primera : Fila 39449612 103 1 44 49 := by decide +kernel
theorem segunda : Fila 220868066 132 2 66 65 := by decide +kernel

theorem desplazar {b l d a p : Nat} (hf : Huella b l d a p) (t : Nat) :
    iterar l (destino (b+2^l*t) d)=V a p t := by
  rw [Dirigir.desplazar,Nat.mul_left_comm (9^d),trasladar,hf.1]
  unfold V
  rw [←hf.2,Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,Nat.mul_assoc,Nat.add_comm]

def Dos :=
  (∀ t : Nat, Banda.Acierto (39449612+2^103*(3^5*t))) ∧
  (∀ t : Nat, Banda.Acierto (220868066+2^132*(3^5*t)))

def Preguntas := Dos ∧
  (∀ u : Nat, u%243=47 → Banda.Acierto (2^126*u))

theorem precisar {u : Nat} :
    (4*(2^126*u)+1)%243=81 ↔ u%243=47 := by
  rw [←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod]
  have h : (4*2^126)%243=193 := by decide
  rw [h]
  have tabla : ∀ i : Fin 243, ((193*i.val)%243+1%243)%243=81 ↔ i.val=47 :=
    by decide +kernel
  exact tabla ⟨u%243,by omega⟩

theorem activar (h : Superficie) (x : Nat) (hr : (4*x+1)%243=81) : Banda.Acierto x :=
  h x (by omega) (by omega)

theorem obtener (h : Superficie) : Preguntas := by
  have uso (b l t : Nat) (hb : (4*b+1)%243=81) : Banda.Acierto (b+2^l*(3^5*t)) := by
    let x := b+2^l*(3^5*t)
    have hy : (4*x+1)%243=81 := by
      unfold x
      rw [Nat.mul_left_comm (2^l),Nat.mul_add,Nat.mul_left_comm 4 (3^5),Nat.add_right_comm]
      rw [show 3^5=243 by decide,Nat.add_mul_mod_self_left]
      exact hb
    exact activar h x hy
  refine ⟨⟨fun t => uso _ _ t primera.1,fun t => uso _ _ t segunda.1⟩,?_⟩
  intro u hu
  exact activar h _ (precisar.mpr hu)

theorem puente {b l a p q : Nat} (hf : Fila b l a p q)
    (h : ∀ t, Banda.Acierto (b+2^l*(3^5*t))) (t : Nat) :
    Junta (V a (p+5) t) (V 1 (q+5) t) := by
  let x := b+2^l*(3^5*t)
  obtain ⟨d,hd,hu,he⟩ := h t
  have hp := hf.2.2 ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hp
  have hb := desplazar hf.2.1 (3^5*t)
  rw [Dirigir.destino_cero] at hb
  have hz := desplazar hp (3^5*t)
  unfold V
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc (3^q)]
  apply (Alturas.tramo (x:=x) (y:=destino x d) _ _).mp he
  · exact ⟨l,0,hb⟩
  · exact ⟨l,0,hz⟩

theorem impar (p t : Nat) : Junta (V 1 p (2*t)) (V 2 (p+1) t) := by
  refine ⟨1,0,?_⟩
  simp only [iterar,V]
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^p) 2]
  exact paso _ (by omega)

theorem ancla (h : Dos) (t : Nat) :
    Junta (V 1 70 t) (V 1 70 (2*t)) :=
  trans (vuelta (puente segunda h.2 t)) (vuelta (impar 70 t))

#print axioms primera
#print axioms segunda
#print axioms ancla

theorem mover (a p j t : Nat) : V a p (3^j*t)=V a (p+j) t := by
  unfold V
  rw [Nat.pow_add,Nat.mul_assoc]

theorem escalera (h : Dos) (k t : Nat) :
    Junta (F t) (V 1 (49+5*k) t) := by
  induction k with
  | zero => exact ⟨0,0,rfl⟩
  | succ k ih =>
    have hv := puente primera h.1 (3^(5*k)*t)
    rw [mover,mover] at hv
    rw [show 49+5*(k+1)=44+5+5*k+5 by omega, Nat.add_right_comm 49 (5*k) 5]
    exact trans ih hv

theorem doble (h : Dos) (t : Nat) : Junta (F t) (F (2*t)) := by
  have ha := ancla h (3^4*t)
  rw [mover,Nat.mul_left_comm 2 (3^4),mover] at ha
  exact trans (escalera h 5 t) (trans ha (vuelta (escalera h 5 (2*t))))

def Doble := ∀ t, Junta (F t) (F (2*t))

theorem pares (h : Doble) (k t : Nat) : Junta (F t) (F (2^k*t)) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact ⟨0,0,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact trans ih (h _)

theorem mitad (p t : Nat) : Junta (V 2 p (2*t)) (V 1 p t) := by
  exact ⟨1,0,by simp only [V,iterar]; rw [Nat.mul_left_comm]; exact paso _ (by omega)⟩

theorem triple (h : Doble) (t : Nat) : Junta (F t) (F (3*t)) := by
  have h4 := pares h 2 t
  rw [show 2^2*t=2*(2*t) by omega] at h4
  have ht := TresUnos.trans h4 (TresUnos.trans (impar 49 (2*t)) (mitad 50 t))
  unfold F
  rw [show 3*t=3^1*t by rfl,mover]
  exact ht

theorem uno (h : Doble) {p : Nat} (hp : 49≤p) (t : Nat) :
    Junta (F t) (V 1 p t) := by
  induction p generalizing t with
  | zero => omega
  | succ p ih =>
    by_cases he : p=48
    · subst p; exact ⟨0,0,rfl⟩
    have hb := ih (by omega) (3*t)
    rw [show 3*t=3^1*t by rfl,mover] at hb
    exact trans (triple h t) hb

theorem dos (h : Doble) {p : Nat} (hp : 50≤p) (t : Nat) :
    Junta (F t) (V 2 p t) := by
  have hg := impar (p-1) t
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at hg
  exact trans (h t) (trans (uno h (by omega : 49≤p-1) _) hg)

#print axioms uno
#print axioms dos

theorem siete : ∀ j : Fin 7, ∃ a : Fin 3, 1≤a.val ∧
    iterar 126 (destino 0 (j.val+1))=a.val ∧
    50≤peso 126 (destino 0 (j.val+1))+2*(j.val+1) := by decide +kernel

theorem visitante (h : Doble) {d : Nat} (hd : 1≤d) (hu : d≤7) (u : Nat) :
    Junta (destino (2^126*u) d) (F u) := by
  obtain ⟨a,ha,he,hp⟩ := siete ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at he hp
  let p := peso 126 (destino 0 d)+2*d
  have hf : Huella 0 126 d a.val p := ⟨he,rfl⟩
  have hg := desplazar hf u
  rw [Nat.zero_add] at hg
  have ht : Junta (F u) (V a.val p u) := by
    change 50≤p at hp
    rcases (show a.val=1 ∨ a.val=2 by omega) with hx|hx
    · rw [hx]; exact uno h (by omega) u
    rw [hx]; exact dos h hp u
  exact TresUnos.trans ⟨126,0,hg⟩ (vuelta ht)

theorem reducir (h : Preguntas) (u : Nat) (hr : (4*(2^126*u)+1)%243=81) :
    Junta u (F u) := by
  obtain ⟨d,hd,hu,he⟩ := h.2 u (precisar.mp hr)
  exact trans (vuelta (show Junta (2^126*u) u from ⟨126,0,dobles 126 u⟩))
    (trans he (visitante (doble h.1) hd hu u))

#print axioms siete
#print axioms reducir

theorem unidades : ∀ a : Fin 243, a.val%3≠0 →
    ∃ r : Fin 162, (4*(2^126*(2^r.val*a.val))+1)%243=81 := by decide +kernel

theorem elegir {t : Nat} (ht : t%3≠0) :
    ∃ r, r<162 ∧ (4*(2^126*(2^r*t))+1)%243=81 := by
  obtain ⟨r,hr⟩ := unidades ⟨t%243,by omega⟩ (by dsimp; omega)
  refine ⟨r.val,r.isLt,?_⟩
  change (4*(2^126*(2^r.val*(t%243)))+1)%243=81 at hr
  rw [←Nat.mul_assoc (2^126),←Nat.mul_assoc 4,Nat.add_mod,Nat.mul_mod_mod,←Nat.add_mod] at hr
  rwa [←Nat.mul_assoc (2^126),←Nat.mul_assoc 4]

theorem comun (h : Preguntas) {t : Nat} (ht : t%3≠0) : Junta t (F t) := by
  obtain ⟨r,_,hr⟩ := elegir ht
  have hv : Junta (2^r*t) t := ⟨r,0,dobles r t⟩
  exact trans (vuelta hv) (trans (reducir h _ hr) (vuelta (pares (doble h.1) r t)))

#print axioms elegir
#print axioms comun
end DosRaices
