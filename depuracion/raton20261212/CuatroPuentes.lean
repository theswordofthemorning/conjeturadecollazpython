/- Cuatro progresiones de P y los quince puntos de los tres ciclos. -/
import FamiliaVeinte
import ReducirAltura

namespace PuentesP
open Salidas Copa SieteRelojes Fuego Alturas SaltoTrece

def formas : List Nat := [4894,16180,628,88]

def Cuatro := ∀ b, b ∈ formas → ∀ t : Nat, 0<t →
  Primero (2^54*(27*t)-b)

def inicios : List (Nat × Nat) :=
  [(1,32),(7,34),(10,35),(5,35),(61,37),(91,38),(136,39),(68,39),
   (34,39),(17,39),(25,40),(37,41),(55,42),(82,43),(41,43)]

def Sitio (h p t : Nat) := 3^p*t-h

def Conectados := ∀ h k, (h,k) ∈ inicios → ∀ p, k≤p → ∀ t, 0<t →
  Junta (Sitio h p t) (Sitio 1 32 t)

def Fila (b e p h q : Nat) :=
  54≤e ∧ 0<b ∧ b<2^54 ∧ b ∈ formas ∧
  3≤p ∧ 5≤q ∧ huella e b=(1,p-3) ∧ huella e (9*b-2)=(h,q-5)

instance (b e p h q : Nat) : Decidable (Fila b e p h q) := by
  unfold Fila
  infer_instance

theorem cortes {b e p h q t : Nat} (hf : Fila b e p h q) (ht : 0<t) :
    let x := 2^e*(27*t)-b
    iterar e x=Sitio 1 p t ∧ iterar e (destino x 1)=Sitio h q t := by
  obtain ⟨he,hb,hb',_,hp,hq,hu,hv⟩ := hf
  have hl : b<2^e*(27*t) := Nat.lt_of_lt_of_le hb'
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) he)
      (Nat.le_mul_of_pos_right _ (by omega)))
  have hx := Nat.sub_add_cancel (Nat.le_of_lt hl)
  have ha := datos hu _ _ hx
  have hh := visitante (d:=1) (datos hv) (by omega) hb hx
  rw [←Nat.mul_assoc (3^(p-3)),show 27=3^3 by decide,←Nat.pow_add,Nat.sub_add_cancel hp] at ha
  rw [←Nat.mul_assoc (3^(q-5+2*1)),show 27=3^3 by decide,←Nat.pow_add,show q-5+2*1+3=q by omega] at hh
  unfold Sitio
  exact ⟨Nat.eq_sub_of_add_eq ha,Nat.eq_sub_of_add_eq hh⟩

theorem enlace {b e p h q t : Nat} (hf : Fila b e p h q) (ht : 0<t) :
    Primero (2^e*(27*t)-b) ↔ Junta (Sitio 1 p t) (Sitio h q t) := by
  obtain ⟨ha,hb⟩ := cortes hf ht
  exact tramo ⟨e,0,ha⟩ ⟨e,0,hb⟩

theorem aplicar {b e p h q t : Nat} (hc : Cuatro) (hf : Fila b e p h q) (ht : 0<t) :
    Junta (Sitio 1 p t) (Sitio h q t) := by
  apply (enlace hf ht).mp
  have he := hf.1
  rw [show 2^e*(27*t)=2^54*(27*(2^(e-54)*t)) by
    rw [Nat.mul_left_comm 27,←Nat.mul_assoc (2^54),←Nat.pow_add,show 54+(e-54)=e by omega]]
  exact hc _ hf.2.2.2.1 _ (Nat.mul_pos (Nat.pow_pos (by decide)) ht)

theorem subir {a p k c t : Nat} (h : ∀ u, 0<u → Junta (Sitio 1 p u) (Sitio a k u))
    (ht : 0<t) : Junta (Sitio 1 (p+c) t) (Sitio a (k+c) t) := by
  unfold Sitio
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
  exact h _ (Nat.mul_pos (Nat.pow_pos (by decide)) ht)

def Dos :=
  (∀ t, 0<t → Junta (Sitio 1 32 t) (Sitio 1 36 t)) ∧
  (∀ t, 0<t → Junta (Sitio 1 43 t) (Sitio 1 36 t))

theorem cuatro (hc : Dos) {i t : Nat} (hi : 32≤i) (ht : 0<t) :
    Junta (Sitio 1 i t) (Sitio 1 (i+4) t) := by
  have hg := subir (c:=i-32) (fun _ hu =>
    hc.1 _ hu) ht
  rwa [show 32+(i-32)=i by omega,show 36+(i-32)=i+4 by omega] at hg

theorem siguiente (hc : Dos) {i t : Nat} (hi : 32≤i) (ht : 0<t) :
    Junta (Sitio 1 i t) (Sitio 1 (i+1) t) := by
  have hg := subir (c:=i-31) (fun _ hu =>
    hc.2 _ hu) ht
  rw [show 43+(i-31)=i+12 by omega,show 36+(i-31)=i+5 by omega] at hg
  exact TresUnos.trans (cuatro hc hi ht)
    (TresUnos.trans (cuatro hc (i:=i+4) (by omega) ht)
      (TresUnos.trans (cuatro hc (i:=i+8) (by omega) ht)
        (TresUnos.trans hg (vuelta (cuatro hc (i:=i+1) (by omega) ht)))))

theorem eje_dos (hc : Dos) {p t : Nat} (hp : 32≤p) (ht : 0<t) :
    Junta (Sitio 1 p t) (Sitio 1 32 t) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases he : p+1=32
    · rw [he]
      exact ⟨0,0,rfl⟩
    exact TresUnos.trans (vuelta (siguiente hc (i:=p) (by omega) ht)) (ih (by omega))

theorem eje (hc : Cuatro) {p t : Nat} (hp : 32≤p) (ht : 0<t) :
    Junta (Sitio 1 p t) (Sitio 1 32 t) :=
  eje_dos ⟨fun _ hu => aplicar hc (show Fila 16180 54 32 1 36 by decide +kernel) hu,
    fun _ hu => aplicar hc (show Fila 4894 54 43 1 36 by decide +kernel) hu⟩ hp ht

#print axioms cortes
#print axioms eje

theorem rama {b e p a k : Nat} (hc : Cuatro) (hf : Fila b e p a k) (hp : 32≤p)
    (s : Nat) (hs : k≤s) (t : Nat) (ht : 0<t) :
    Junta (Sitio a s t) (Sitio 1 32 t) := by
  have hg := subir (c:=s-k) (fun _ hu => aplicar hc hf hu) ht
  rw [show k+(s-k)=s by omega] at hg
  exact TresUnos.trans (vuelta hg) (eje hc (by omega) ht)

theorem mapa (hc : Cuatro) : Conectados := by
  intro a k hh
  simp only [inicios,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun _ hp _ ht => eje hc hp ht
  · exact rama hc (show Fila 628 54 46 7 34 by decide +kernel) (by decide)
  · exact rama hc (show Fila 628 55 47 10 35 by decide +kernel) (by decide)
  · exact rama hc (show Fila 628 56 48 5 35 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 54 50 61 37 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 55 51 91 38 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 56 52 136 39 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 57 53 68 39 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 58 54 34 39 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 59 55 17 39 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 60 56 25 40 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 61 57 37 41 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 62 58 55 42 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 63 59 82 43 by decide +kernel) (by decide)
  · exact rama hc (show Fila 88 64 60 41 43 by decide +kernel) (by decide)

theorem vuelve {b p h q k : Nat} (hc : Conectados)
    (hf : Fila b 54 p h q) (hp : 32≤p) (hh : (h,k) ∈ inicios) (hq : k≤q)
    (t : Nat) (ht : 0<t) : Primero (2^54*(27*t)-b) := by
  apply (enlace hf ht).mpr
  exact TresUnos.trans (hc 1 32 (by decide) p hp t ht) (vuelta (hc h k hh q hq t ht))

theorem equivalencia : Cuatro ↔ Conectados := by
  refine ⟨mapa,?_⟩
  intro hc b hb
  simp only [formas,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact vuelve (k:=32) hc (show Fila 4894 54 43 1 36 by decide +kernel)
      (by decide) (by decide) (by decide)
  · exact vuelve (k:=32) hc (show Fila 16180 54 32 1 36 by decide +kernel)
      (by decide) (by decide) (by decide)
  · exact vuelve (k:=34) hc (show Fila 628 54 46 7 34 by decide +kernel)
      (by decide) (by decide) (by decide)
  · exact vuelve (k:=37) hc (show Fila 88 54 50 61 37 by decide +kernel)
      (by decide) (by decide) (by decide)

#print axioms mapa
#print axioms equivalencia

def Sirve (e h d : Nat) :=
  let z := huella e (origen h d)
  ∃ r ∈ inicios, z.1=r.1 ∧ r.2≤z.2+2*d

instance (e h d : Nat) : Decidable (Sirve e h d) := by unfold Sirve; infer_instance

theorem reunir {e h t x d : Nat} (hc : Conectados) (hh : 0<h) (ht : 0<t)
    (hx : x+h=2^e*t) (hs : Sirve e h d) :
    Junta (destino x d) (Sitio 1 32 t) := by
  obtain ⟨⟨a,k⟩,hm,ha,hs⟩ := hs
  have he := visitante (d:=d) (datos (e:=e) (h:=origen h d)
    (b:=(huella e (origen h d)).1) (s:=(huella e (origen h d)).2) rfl)
    (forma hh) hh hx
  rw [ha] at he
  exact TresUnos.trans ⟨e,0,Nat.eq_sub_of_add_eq he⟩ (hc _ _ hm _ hs t ht)

theorem par_de_sitios {e h x d : Nat} (hc : Conectados) (hh : 0<h)
    (hx : 2^e ∣ x+h) (ha : Sirve e h 0) (hb : Sirve e h d) :
    Junta x (destino x d) := by
  obtain ⟨t,ht⟩ := hx
  have hp : 0<t := Nat.pos_of_ne_zero (by intro he; rw [he,Nat.mul_zero] at ht; omega)
  have hu := reunir hc hh hp ht ha
  rw [Dirigir.destino_cero] at hu
  exact TresUnos.trans hu (vuelta (reunir hc hh hp ht hb))

def Cubre (x : Nat) := ∃ h e d, 0<h ∧ h≤2^e ∧ 1≤d ∧ d≤7 ∧ 2^e ∣ x+h ∧
  Sirve e h 0 ∧ Sirve e h d

theorem acierto {x : Nat} (hc : Cuatro) (hx : Cubre x) : Banda.Acierto x := by
  obtain ⟨_,_,d,hh,_,hd,hu,he,h0,h1⟩ := hx
  exact ⟨d,hd,hu,par_de_sitios (mapa hc) hh he h0 h1⟩

def fases : List Nat := [1,5,7,10,17,25,37,55,82,41,61,91,136,68,34,316,472,16]

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

theorem tabla68 : ∀ h ∈ fases, 0<h ∧ h≤2^68 ∧ Sirve 68 h 0 ∧ Sirve 68 h 1 :=
  by decide +kernel

theorem tabla194 : ∀ h ∈ fases, ∀ d : Fin 8, Sirve 194 h d.val :=
  by decide +kernel

theorem siete {x h d : Nat} (hc : Cuatro) (hh : h ∈ fases) (hd : d≤7)
    (hx : 2^194 ∣ x+h) : Junta x (destino x d) :=
  par_de_sitios (mapa hc) (tabla68 h hh).1 hx
    (tabla194 h hh ⟨0,by decide⟩) (tabla194 h hh ⟨d,by omega⟩)

#print axioms acierto
#print axioms tabla68
#print axioms tabla194
#print axioms siete
end PuentesP
