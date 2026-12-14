/- Una misma regla de 65 pasos, repetida a cualquier profundidad finita. -/
import CruceOnce
namespace Transporte
open Salidas Copa Demora TresUnos

def a65 := 28466676220907949017
def b65 := 38603880161019993
def Tramo (k r : Nat) := ∃ t, k=a65+2^65*t ∧ r=b65+3^35*t

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem origen65 : Tabla a65 65 35 (fila b65-1) (fila b65) := by decide +kernel
theorem vecino65 : iterar 65 (fila a65-1)=fila b65 ∧ peso 65 (fila a65-1)=35 :=
  by decide +kernel

theorem tramo {k r : Nat} (h : Tramo k r) :
    iterar 65 (fila k)=fila r-1 ∧ iterar 65 (fila k-1)=fila r ∧
    ∀ j, 1≤j → j≤7 → iterar 65 (sitio k j)=fila r := by
  obtain ⟨t,rfl,rfl⟩ := h
  constructor
  · have hx := tabla_entera origen65 t 0 (by decide)
    rw [cero,if_pos rfl] at hx
    unfold fila at *
    omega
  constructor
  · rw [show fila (a65+2^65*t)-1=fila a65-1+2^65*(15*t) from by unfold fila; omega,
        trasladar, vecino65.1, vecino65.2]
    unfold fila
    omega
  intro j hj hu
  rw [tabla_entera origen65 t j hu, if_neg (show j≠0 by omega)]
  unfold fila
  omega

theorem factor {k r : Nat} (h : Tramo k r) :
    r<k ∧ 737*fila r<fila k ∧ fila k<738*fila r := by
  obtain ⟨t,rfl,rfl⟩ := h
  unfold fila a65 b65
  omega

theorem enlace65 {k r u : Nat} (h : Tramo k r) (g : Tramo r u) :
    Transfiere k r 130 := by
  intro j hj hu
  right
  refine ⟨⟨130,65,by decide,by decide,?_⟩,⟨65,0,by decide,by decide,(tramo h).2.2 j hj hu⟩⟩
  rw [show 130=65+65 by decide,sumar,(tramo h).1,(tramo g).2.1,(tramo g).2.2 j hj hu]

def Cadena : Nat → Nat → Nat → Prop
  | 0,k,u => k=u
  | d+1,k,u => ∃ r, Tramo k r ∧ Cadena d r u

theorem escalas (d k u : Nat) (h : Cadena d k u) :
    737^d*fila u≤fila k ∧ fila k≤738^d*fila u := by
  induction d generalizing k with
  | zero =>
    change k=u at h
    simp [h]
  | succ d ih =>
    obtain ⟨r,hr,hs⟩ := h
    have := ih r hs
    have ht := factor hr
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc 737,Nat.mul_assoc 738]
    omega

theorem progresion (d : Nat) :
    ∃ A B, ∀ v, Cadena d (A+2^(65*d)*v) (B+3^(35*d)*v) := by
  induction d with
  | zero => exact ⟨0,0,fun _ => by simp [Cadena]⟩
  | succ d ih =>
    obtain ⟨A,B,ha⟩ := ih
    obtain ⟨t,w,_,ht⟩ := elegir (65*d) (3^35) (b65+3^35*A-A) (by decide)
      (by unfold b65; omega)
    refine ⟨a65+2^65*(A+t),B+3^(35*d)*w,fun v => ?_⟩
    refine ⟨A+2^(65*d)*(w+3^35*v),⟨A+t+2^(65*d)*v,?_,?_⟩,?_⟩
    · rw [Nat.mul_succ, Nat.add_comm (65*d),Nat.pow_add,Nat.mul_assoc,Nat.mul_add (2^65)]
      omega
    · rw [Nat.mul_add (2^(65*d)),Nat.mul_left_comm _ (3^35),Nat.mul_add (3^35)]
      omega
    · rw [Nat.mul_succ 35,Nat.pow_add,Nat.mul_assoc, Nat.add_assoc,← Nat.mul_add]
      exact ha _

#print axioms origen65
#print axioms vecino65
#print axioms tramo
#print axioms factor
#print axioms enlace65
#print axioms escalas
#print axioms progresion

def altura65 (k : Nat) := 36843456602320103525*k+23116748361171020643

theorem cambio65 {k r : Nat} (h : Tramo k r) :
    3^35*altura65 k=2^65*altura65 r := by
  obtain ⟨t,rfl,rfl⟩ := h
  unfold altura65 a65 b65
  omega

theorem cancelar_impar (d a b : Nat) (ho : a%2=1) (h : 2^d ∣ a*b) :
    2^d ∣ b := by
  induction d generalizing b with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ'] at h
    obtain ⟨v,hv⟩ := h
    have he : a*b%2=0 := by rw [hv,Nat.mul_assoc]; omega
    rw [Nat.mul_mod,ho] at he
    simp at he
    have hb : b=2*(b/2) := by omega
    rw [hb,Nat.mul_left_comm a 2,Nat.mul_assoc] at hv
    have hh := ih (b/2) ⟨v,by omega⟩
    obtain ⟨z,hz⟩ := hh
    exact ⟨z,by rw [Nat.pow_succ', Nat.mul_assoc,←hz]; omega⟩

theorem entrada65 {k : Nat} (h : 2^65 ∣ altura65 k) : ∃ r, Tramo k r := by
  have ha : 2^65 ∣ altura65 a65 := by decide +kernel
  have lejos (u v : Nat) (hu : 2^65 ∣ altura65 u) (hv : 2^65 ∣ altura65 v) :
      2^65 ∣ u-v := by
    have ht := Nat.dvd_sub hu hv
    unfold altura65 at ht
    rw [Nat.add_sub_add_right,← Nat.mul_sub] at ht
    exact cancelar_impar _ _ _ (by decide) ht
  have hk : a65≤k := by
    have hz := Nat.dvd_iff_mod_eq_zero.mp (lejos a65 k ha h)
    rw [Nat.mod_eq_of_lt (by unfold a65; omega)] at hz
    omega
  obtain ⟨v,hv⟩ := lejos k a65 h ha
  exact ⟨b65+3^35*v,v,by omega,rfl⟩

theorem exacta (d k : Nat) : (∃ u, Cadena d k u) ↔ 2^(65*d) ∣ altura65 k := by
  induction d generalizing k with
  | zero => simp [Cadena]
  | succ d ih =>
    rw [Nat.mul_succ,Nat.add_comm (65*d),Nat.pow_add]
    constructor
    · rintro ⟨u,r,h,g⟩
      obtain ⟨m,hm⟩ := (ih r).mp ⟨u,g⟩
      rw [←Nat.pow_add]
      apply cancelar_impar _ (3^35) _ (by decide)
      rw [Nat.pow_add,cambio65 h,hm,←Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    · rintro ⟨m,hm⟩
      rw [Nat.mul_assoc] at hm
      obtain ⟨r,hr⟩ := entrada65 (k:=k) ⟨_,hm⟩
      have ht := cambio65 hr
      rw [hm,Nat.mul_left_comm (3^35) (2^65),Nat.mul_left_comm (3^35) (2^(65*d))] at ht
      obtain ⟨u,hu⟩ := (ih r).mpr ⟨3^35*m,by omega⟩
      exact ⟨u,r,hr,hu⟩

#print axioms cambio65
#print axioms exacta


theorem final_tramo {k r m M : Nat} (ht : Tramo k r) (h : Final m (fila r-1) M) :
    Final (65+m) (fila k-1) M := by
  have hk : fila k-1+1=fila k := by unfold fila; omega
  have hr : fila r-1+1=fila r := by unfold fila; omega
  unfold Final at *
  rw [hr] at h
  rw [hk,Nat.add_assoc, sumar, sumar 65 m, sumar 65 (m+1), sumar 65 (m+1),
    (tramo ht).1,(tramo ht).2.1]
  exact ⟨Ne.symm h.1,h.2.2,h.2.1⟩

theorem final_cadena {d k u m M : Nat} (hc : Cadena d k u) (h : Final m (fila u-1) M) :
    Final (65*d+m) (fila k-1) M := by
  induction d generalizing k with
  | zero =>
    change k=u at hc
    simpa [hc]
  | succ d ih =>
    obtain ⟨r,hr,hg⟩ := hc
    rw [Nat.mul_succ,Nat.add_comm (65*d),Nat.add_assoc]
    exact final_tramo hr (ih hg)

theorem siete_cadena {d k u m M : Nat} (hc : Cadena (d+1) k u)
    (hm : 2<M) (hl : Llega M) (h : Final m (fila u-1) M) :
    Vertical k (65*(d+1)+m+1) M := by
  obtain ⟨r,hr,hg⟩ := hc
  have hf := final_cadena hg h
  intro j hj hu
  rw [Nat.mul_succ,Nat.add_comm (65*d),Nat.add_assoc 65]
  exact consecutivos (a:=65) (b:=65) hm hl hf
    (.inl ⟨(tramo hr).1,by rw [(tramo hr).2.2 j hj hu]; unfold fila; omega⟩)


#print axioms final_cadena
#print axioms siete_cadena

open Banda

theorem corte65 : (∀ n, 0<n → Llega n) ↔
    ∀ k, ¬ 2^130 ∣ altura65 k → Acierto (fila k) := by
  constructor
  · exact fun h k _ => Ramas.once.mp h k
  intro h
  apply (criterio (fun _ => 130)).mpr
  intro k _ hsin
  apply h
  intro hd
  obtain ⟨u,r,hr,s,hs,_⟩ := (exacta 2 k).mpr hd
  exact hsin r (factor hr).1 (enlace65 hr hs)

#print axioms corte65

-- Para prescribir el tiempo final sin añadir otro tramo de 65.
theorem elegir_fin (B f q N : Nat) (hq : 3≤q) :
    ∃ v M, N≤v ∧ 2<M ∧ Llega M ∧ Final (q-1) (fila (B+3^f*v)-1) M ∧
      ∀ r, ¬Tramo (B+3^f*v) r := by
  by_cases hc : q≤65
  · obtain ⟨v,M,hv,hm,hl,hf⟩ := construir (q-1) (fila B-1) f N (by omega)
      (by unfold fila; omega)
    rw [show fila B-1+15*3^f*v=fila (B+3^f*v)-1 by
      rw [Nat.mul_assoc]; unfold fila; omega] at hf
    refine ⟨v,M,hv,hm,hl,hf,?_⟩
    intro r ht
    have he := hf.2.1.trans hf.2.2.symm
    let u := B+3^f*v
    rw [show fila (B+3^f*v)-1+1=fila u by unfold u fila; omega] at he
    have hh := congrArg (iterar (65-q)) he
    rw [←sumar,←sumar,show q-1+1+(65-q)=65 by omega,(tramo ht).2.1,(tramo ht).1] at hh
    unfold fila at hh
    omega
  let c := 15*3^f
  have ho : c%2=1 := by unfold c; rw [Nat.mul_mod,Nat.pow_mod]; simp
  obtain ⟨a,b,hb,ha⟩ := elegir 8 c (fila B-2+c*N) ho (by unfold fila; omega)
  obtain ⟨t,M,_,hm,hl,hf⟩ := construir (q-9) (3^4*b+1) (4+f) 0 (by omega) (by omega)
  let v := N+a+2^8*t
  let w := b+c*t
  have h1 : fila (B+3^f*v)=4^4*w+2 := by
    unfold fila at *
    rw [Nat.mul_add 15,←Nat.mul_assoc 15 (3^f)]
    change 15*B+c*v+11=_
    unfold v w
    rw [Nat.mul_add c,Nat.mul_left_comm c (2^8),Nat.mul_add c,Nat.mul_add (4^4)]
    omega
  have h2 : 3^4*b+1+15*3^(4+f)*t=3^4*w+1 := by
    unfold w c
    rw [Nat.pow_add, Nat.mul_add (3^4), Nat.mul_left_comm 15 (3^4),
        Nat.mul_assoc (3^4) (15*3^f)]
    omega
  rw [h2] at hf
  refine ⟨v,M,by unfold v; omega,hm,hl,?_,?_⟩
  · rw [h1,show 4^4*w+2-1=4^4*w+1 by omega]
    unfold Final
    rw [show q-1=2*4+(q-9) by omega,Nat.add_assoc (2*4) (q-9),sumar,
      sumar (2*4) (q-9),sumar (2*4) (q-9+1),sumar (2*4) (q-9+1),
      (pares 4 w).1,show 4^4*w+1+1=4^4*w+2 by omega,(pares 4 w).2]
    exact hf
  · intro r ht
    obtain ⟨m,he,_⟩ := ht
    rw [he] at h1
    unfold fila a65 at h1
    omega

theorem forzar (d q N : Nat) (hq : 3≤q) :
    ∃ k u M, N≤k ∧ Cadena (d+1) k u ∧ (∀ r, ¬Tramo u r) ∧ 2<M ∧ Llega M ∧
      Final (q-1) (fila u-1) M ∧ Vertical k (65*(d+1)+q) M := by
  obtain ⟨A,B,ht⟩ := progresion (d+1)
  obtain ⟨v,M,hv,hm,hl,hf,hn⟩ := elegir_fin B (35*(d+1)) q N hq
  have hs := siete_cadena (ht v) hm hl hf
  rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : 1≤q)] at hs
  have hg := Nat.le_mul_of_pos_left v (Nat.two_pow_pos (65*(d+1)))
  exact ⟨_,_,M,by omega,ht v,hn,hm,hl,hf,hs⟩

#print axioms elegir_fin
#print axioms forzar

theorem base_mitad65 : iterar 64 (fila (a65/2))=fila b65 ∧
    peso 64 (fila (a65/2))=35 := by decide +kernel

theorem mitad65 {k r : Nat} (h : Tramo k r) :
    iterar 64 (fila (k/2))=fila r := by
  obtain ⟨t,rfl,rfl⟩ := h
  rw [show fila ((a65+2^65*t)/2)=fila (a65/2)+2^64*(15*t) by unfold fila; omega,
    trasladar,base_mitad65.1,base_mitad65.2]
  unfold fila
  omega

theorem mitad_cadena {d k u m M : Nat} (hc : Cadena (d+1) k u)
    (hm : 2<M) (hl : Llega M) (h : Final m (fila u-1) M) :
    Primero (fila k) (fila (k/2)) (65*(d+1)+m+1) (65*(d+1)+m) M := by
  obtain ⟨r,hr,hg⟩ := hc
  have hf := final_cadena hg h
  rw [Nat.mul_succ,Nat.add_comm (65*d),Nat.add_assoc 65,
    show 65+(65*d+m)=64+(65*d+m)+1 by omega]
  rw [show 64+(65*d+m)+1+1=65+(65*d+m)+1 by omega]
  exact consecutivos (a:=65) (b:=64) hm hl hf
    (.inl ⟨(tramo hr).1,by rw [mitad65 hr]; unfold fila; omega⟩)

open SaltoTrece

theorem reducir65 {k r j : Nat} (ht : Tramo k r) (hl : 1≤j) (hu : j≤7) :
    (Junta (fila k) (sitio k j) ↔ Junta (fila r-1) (fila r)) ∧
    (Junta (fila k) (sitio k j) ↔ Junta (fila k) (fila (k/2))) := by
  have hx : Junta (fila k) (fila r-1) := ⟨65,0,(tramo ht).1⟩
  have hj : Junta (sitio k j) (fila r) := ⟨65,0,(tramo ht).2.2 j hl hu⟩
  have hy : Junta (sitio k j) (fila (k/2)) := ⟨65,64,((tramo ht).2.2 j hl hu).trans
    (mitad65 ht).symm⟩
  exact ⟨⟨fun h => trans (vuelta hx) (trans h hj),fun h => trans hx (trans h (vuelta hj))⟩,
    ⟨fun h => trans h hy,fun h => trans h (vuelta hy)⟩⟩

#print axioms base_mitad65
#print axioms mitad_cadena
#print axioms reducir65
end Transporte
