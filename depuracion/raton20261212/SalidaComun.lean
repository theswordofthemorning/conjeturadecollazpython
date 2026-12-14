/- En la misma progresión se conservan la ventaja temprana y los siete plazos finitos. -/
import SalidaSiete
namespace SalidaIndice
open FijoP Salidas SieteRelojes

theorem extender {x y i h : Nat} (hi : i≤h) (he : iterar i x=iterar i y) :
    iterar h x=iterar h y := by
  rw [←Nat.add_sub_of_le hi,sumar,sumar i _ y,he]

def Final (r t c k : Nat) :=
  Ventana r t c k ∧ ∀ d, 1≤d → d≤7 →
    let H := tiempo r+(k+coste k (pasos c) d)
    iterar H (punto r t)=iterar H (destino (punto r t) d)

theorem comun {r t c k : Nat} (h : Final r t c k) {d : Nat} (hd : 1≤d) (hu : d≤7) :
    let H := tiempo r+(k+coste k (pasos c) 7)
    iterar H (punto r t)=iterar H (destino (punto r t) d) := by
  exact extender (Nat.add_le_add_left (Nat.add_le_add_left (creciente _ _ hu) _) _) (h.2 d hd hu)

theorem termino {r t c k n : Nat} (ht : t%2=1) (hc : c=3 ∨ c=5)
    (hk : 768≤k) (hr : k≤r) (hz : z r t+c=2^k*n) (hn : n%2=1)
    (hw : Residuo c k n)
    (hh : ∀ d, 1≤d → d≤7 → ∃ e, e≤coste k (pasos c) d ∧ Cierra c k e n d) :
    Final r t c k := by
  refine ⟨resultado ht hc hk hr hz hn hw,?_⟩
  intro d hd hu H
  obtain ⟨e,he,ha⟩ := hh d hd hu
  apply extender (by unfold H; omega : tiempo r+(k+e)≤H)
  obtain ⟨h1,h2⟩ := posiciones hd hu r t
  rw [sumar,sumar (tiempo r) _ (destino _ _),h1,h2]
  exact ha _ hz

theorem preparar {c k : Nat} (hc : c=3 ∨ c=5) (hk : 768≤k) :
    ∃ H P, H≤coste k (pasos c) 7 ∧ P<2^H ∧ P%2=1 ∧ ∀ u,
      let n := P+2^H*u
      n%2=1 ∧ Residuo c k n ∧
        ∀ d, 1≤d → d≤7 → ∃ e, e≤coste k (pasos c) d ∧ Cierra c k e n d := by
  obtain ⟨p,hp,ho,hw⟩ := elegir hc k
  obtain ⟨l,v,hl,hv,he⟩ := armar (p:=p) (k:=k) hc (by omega) (by omega) (pasos c) 7 (by decide)
  have hd : 2 ∣ 2^(pasos c) :=
    Nat.pow_dvd_pow 2 (by unfold pasos; split <;> decide : 1≤pasos c)
  have hi (b : Nat) : (p+2^(pasos c)*b)%2=1 := by
    obtain ⟨m,hm⟩ := hd
    rw [hm,Nat.mul_assoc,Nat.add_mul_mod_self_left,ho]
  refine ⟨pasos c+l,p+2^(pasos c)*v,hl,?_,hi _,?_⟩
  · have := Nat.mul_le_mul_left (2^(pasos c)) (show v+1≤2^l from hv)
    rw [Nat.mul_succ,←Nat.pow_add] at this
    omega
  intro u
  dsimp only
  rw [Nat.pow_add 2 (pasos c) l,Nat.add_assoc p,Nat.mul_assoc (2^(pasos c)),←Nat.mul_add]
  exact ⟨hi _,hw _,he u⟩

#print axioms preparar
#print axioms comun


theorem subclase {r t k c : Nat} (ht : t%2=1) (hc : c=3 ∨ c=5)
    (hk : 768≤k) (hr : k≤r) (hz : z r t%2^k=2^k-c) :
    ∃ H v, H≤coste k (pasos c) 7 ∧ ∀ j,
      Final (r+2^(k-2)*(v+2^H*j)) t c k := by
  obtain ⟨H,P,hH,hP,ho,hw⟩ := preparar hc hk
  let a := r+2^(k-2)*H
  have ha : r+H≤a := Nat.add_le_add_left
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _
  have h0 : z a t%2^k=2^k-c := by
    have hs : 2^(k-2)*H=2*(2^(k-3)*H) := by
      rw [←Nat.mul_assoc,←Nat.pow_succ',show (k-3).succ=k-2 by omega]
    unfold a
    rw [hs,trasladar_z (by omega),show 2^k=2^(k-3+3) by rw [Nat.sub_add_cancel (by omega : 3≤k)],
      Banda.periodo,Nat.mul_mod_right,Nat.pow_zero,Nat.one_mul,Nat.sub_add_cancel (by omega : 3≤k),hz]
  have h8 : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k)
  obtain ⟨v,_,hv⟩ := elevar ht (by omega) (by omega) (by omega) (by omega) h0 hP ho
  refine ⟨H,H+v,hH,?_⟩
  intro j
  rw [Nat.add_assoc H,Nat.mul_add (2^(k-2)) H,←Nat.add_assoc]
  obtain ⟨u,hu⟩ := hv j
  obtain ⟨h1,h2,h3⟩ := hw u
  exact termino ht hc hk (by omega) hu h1 h2 h3

theorem todos {t k : Nat} (ht : t%2=1) (hk : 768≤k) :
    ∃ H b, H≤coste k (pasos (fase t)) 7 ∧ ∀ j,
      Final (b+2^(k-2+H)*j) t (fase t) k := by
  obtain ⟨r,hr,_,he⟩ := origen ht hk
  have hz := he 0
  rw [Nat.mul_zero,Nat.add_zero] at hz
  obtain ⟨H,v,hH,hv⟩ := subclase ht (fase_ok t) hk hr hz
  refine ⟨H,r+2^(k-2)*v,hH,?_⟩
  intro j
  rw [Nat.pow_add,Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add]
  exact hv j

#print axioms subclase
#print axioms todos
end SalidaIndice
