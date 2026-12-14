/- Trasladar el acierto de una posición inicial a siete fases con el mismo t. -/
import TreintaDos

namespace CadenaFases
open Salidas SieteRelojes Copa TresUnos Fuego PuentesP SaltoTrece

def Hip (K : Nat) := ∀ x, 81∣4*x+1 → ¬3^K∣4*x+1 → Banda.Acierto x

def Enlace (K h p : Nat) := Hip K → ∀ t : Nat, 0<t →
    Junta (Sitio h p t) (Sitio 1 68 t)

theorem siete {K : Nat} (hk : 5≤K) (h : Hip K) (t : Nat) (ht : 0<t) :
    CotaRama.Une 7 (3^68*t) := by
  obtain ⟨hu,hv⟩ := CorteQ.superficie ht
  exact (CorteQ.reduccion ht).mp (h _ hu (fun he =>
    hv (Nat.dvd_trans (Nat.pow_dvd_pow 3 hk) he)))

theorem alternar {v : Nat} (hv : v%2=1)
    (ha : CotaRama.Une 7 v) (hb : CotaRama.Une 7 (3*v)) :
    Junta (v-1) (3*v-1) := by
  by_cases hm : v%4=3
  · exact pareja v hm
  have hp := pareja (3^7*v) (by omega)
  unfold CotaRama.Une at ha hb
  rw [Nat.mul_left_comm] at hb
  exact trans ha (trans hp (vuelta hb))

theorem lado {K t : Nat} (hk : 5≤K) (h : Hip K) (ht : t%2=1) :
    Junta (Sitio 1 68 t) (Sitio 1 68 (3*t)) := by
  have ha := siete hk h t (by omega)
  have hb := siete hk h (3*t) (by omega)
  unfold Sitio
  rw [Nat.mul_left_comm (3^68) 3] at hb ⊢
  apply alternar _ ha hb
  rw [Nat.mul_mod,ht,Nat.pow_mod]

theorem referencia {K t : Nat} (hk : 5≤K) (h : Hip K) (ht : 0<t) :
    Junta (Sitio 1 68 t) (Sitio 1 68 (3*t)) := by
  obtain ⟨k,v,rfl,hv⟩ := descomponer t ht
  have ha := PuentesP.giro (PruebaM.unos k) (by decide : 1≤3^68) (by omega : 0<v)
  have hb := PuentesP.giro (PruebaM.unos k) (by decide : 1≤3^68) (by omega : 0<3*v)
  rw [Nat.mul_left_comm (3^k)] at hb
  rw [Nat.mul_left_comm 3 (2^k)]
  have ho : (3^k*v)%2=1 := by rw [Nat.mul_mod,hv,Nat.pow_mod]; simp
  exact trans ha (trans (lado hk h ho) (vuelta hb))

theorem base (K : Nat) : Enlace K 1 68 := fun _ _ _ => ⟨0,0,rfl⟩

theorem mas {K a p : Nat} (hk : 5≤K) (hc : Enlace K a p) : Enlace K a (p+1) := by
  intro h t ht
  have hh := hc h (3*t) (by omega)
  unfold Sitio at hh ⊢
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact trans hh (vuelta (referencia hk h ht))

theorem alzar {K a p q : Nat} (hk : 5≤K) (hc : Enlace K a p) (hu : p≤q) :
    Enlace K a q := by
  induction q with
  | zero => rwa [show p=0 by omega] at hc
  | succ q ih =>
    by_cases he : p=q+1
    · rwa [he] at hc
    exact mas hk (ih (by omega))

#print axioms referencia
#print axioms alzar

abbrev Par := Nat × Nat
def Sit (a : Par) (t : Nat) := Sitio a.1 a.2 t

def Origen (K b l r : Nat) :=
  0<b ∧ b<2^l*3^r ∧ 4≤r ∧ 81∣4*b-1 ∧ ¬3^(min K r)∣4*b-1

instance (K b l r : Nat) : Decidable (Origen K b l r) := by
  unfold Origen
  infer_instance

def perfil (b l r d : Nat) : Par :=
  let x := huella l (origen b d)
  (x.1,x.2+2*d+r)

def salidas (b l r : Nat) := [1,2,3,4,5,6,7].map (perfil b l r)

theorem suma {K b l r t : Nat} (ho : Origen K b l r) (ht : 0<t) :
    ∃ x, x+b=2^l*(3^r*t) ∧ 81∣4*x+1 ∧ ¬3^K∣4*x+1 := by
  obtain ⟨hb,hv,hr,ha,hu⟩ := ho
  have h1 := Nat.le_trans (Nat.le_of_lt hv) (Nat.le_mul_of_pos_right (2^l*3^r) ht)
  rw [Nat.mul_assoc] at h1
  let x := 2^l*(3^r*t)-b
  have hx : x+b=2^l*(3^r*t) := Nat.sub_add_cancel h1
  have div {u : Nat} (he : u≤r) : 3^u ∣ 4*x+1+(4*b-1) := by
    rw [show 4*x+1+(4*b-1)=4*(x+b) by omega,hx]
    apply Nat.dvd_mul_left_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 he) t
  refine ⟨x,hx,?_,?_⟩
  · have hv' : 81 ∣ 4*x+1+(4*b-1) := div hr
    omega
  intro he
  have hd := Nat.dvd_trans (Nat.pow_dvd_pow 3 (Nat.min_le_left K r)) he
  exact hu ((Nat.dvd_add_right hd).mp (div (Nat.min_le_right K r)))

theorem computo {b l r x t : Nat} (hb : 0<b) (hx : x+b=2^l*(3^r*t)) (d : Nat) :
    iterar l (destino x d)=Sit (perfil b l r d) t := by
  let z := huella l (origen b d)
  have he := visitante (d:=d) (datos (e:=l) (h:=origen b d) (b:=z.1) (s:=z.2) rfl)
    (Fuego.forma hb) hb hx
  rw [←Nat.mul_assoc,←Nat.pow_add] at he
  exact Nat.eq_sub_of_add_eq he

theorem ruta {K b l r : Nat} (ho : Origen K b l r)
    (h : Hip K) {t : Nat} (ht : 0<t) :
    ∃ a ∈ salidas b l r, Junta (Sit (perfil b l r 0) t) (Sit a t) := by
  obtain ⟨x,hx,ha,hv⟩ := suma ho ht
  obtain ⟨d,hd,hu,he⟩ := h x ha hv
  have hi := computo ho.1 hx 0
  rw [Dirigir.destino_cero] at hi
  refine ⟨perfil b l r d,List.mem_map.mpr ⟨d,?_,rfl⟩,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil]; omega
  exact (Alturas.tramo (x:=x) (y:=destino x d) ⟨l,0,hi⟩
    ⟨l,0,computo ho.1 hx d⟩).mp he

#print axioms ruta

def Lista (K : Nat) (ys : List Par) := ∀ a ∈ ys, Enlace K a.1 a.2

theorem vacia (K : Nat) : Lista K [] := by simp [Lista]

theorem poner {K h p : Nat} {ys : List Par} (hc : Enlace K h p) (hl : Lista K ys) :
    Lista K ((h,p)::ys) := by
  intro a ha
  rcases List.mem_cons.mp ha with he|he
  · rw [he]; exact hc
  exact hl a he

theorem paso (b l r : Nat) {K a p : Nat} {ys : List Par}
    (ho : Origen K b l r) (he : perfil b l r 0=(a,p)) (hs : salidas b l r=ys)
    (hz : Lista K ys) : Enlace K a p := by
  intro h t ht
  obtain ⟨v,hv,hg⟩ := ruta ho h ht
  rw [he] at hg
  rw [hs] at hv
  exact trans hg (hz v hv h t ht)

theorem inverso (b l r : Nat) {K a p c q : Nat}
    (ho : Origen K b l r) (he : perfil b l r 0=(c,q))
    (hs : salidas b l r=List.replicate 7 (a,p)) (hz : Enlace K c q) :
    Enlace K a p := by
  intro h t ht
  obtain ⟨v,hv,hg⟩ := ruta ho h ht
  rw [hs] at hv
  have heq : v=(a,p) := (List.mem_replicate.mp hv).2
  rw [he,heq] at hg
  exact trans (vuelta hg) (hz h t ht)

theorem final {K : Nat} (hk : 5≤K) (hc : Enlace K 1 K) :
    CotaRama.Ley ↔ Hip K := by
  constructor
  · intro h x hx _
    have he := Segunda.criterio.mp h (x/81)
    rwa [show Segunda.Q (x/81)=x by unfold Segunda.Q; omega] at he
  intro h
  apply Segunda.criterio.mpr
  intro k
  by_cases he : 3^K∣4*Segunda.Q k+1
  · obtain ⟨t,ht⟩ := he
    have hp : 0<t := Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.mul_zero] at ht; omega)
    have hj := trans (hc h t hp) (vuelta (mas hk hc h t hp))
    unfold Sitio at hj
    rw [Nat.pow_succ',Nat.mul_assoc,←ht] at hj
    have hs := (CotaRama.reducir 1 (Segunda.Q k)).mp hj
    exact ⟨1,by decide,by decide,hs⟩
  exact h _ (by unfold Segunda.Q; omega) he

#print axioms paso
#print axioms inverso
#print axioms final
end CadenaFases
