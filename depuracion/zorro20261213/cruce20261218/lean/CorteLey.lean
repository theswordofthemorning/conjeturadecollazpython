import PadresCompletos
import Rangos

/-!
  Una única cota de error para cualquier pregunta acerca del mínimo de reunión.
  La suma es finita. Identificar los pesos positivos de la lista sigue requiriendo
  trabajo sobre las familias. Ningún límite aquí intercambia módulo y muestra.
-/
namespace Raices
open Finset CollatzLocal CollatzLocal.Descent IgualdadIdentitaria Auditoria
open scoped Classical

noncomputable def recorte (n : ℕ) : Finset ℕ :=
  (lista n).filter (· < 2^(19+n))

theorem en_recorte {m : ℕ} (hm : Minimo m) (n : ℕ) :
    m ∈ recorte n ↔ m < 2^(19+n) :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨contiene hm h,h⟩⟩

theorem exacta_altura (n : ℕ) :
    Junta n = Color (fun m => m < 2^(19+n)) := by
  funext x
  apply propext
  constructor
  · rintro ⟨m,_,hm,hl,he⟩
    exact ⟨m,hm,hl,he⟩
  · rintro ⟨m,hm,hl,he⟩
    exact ⟨m,contiene hm hl,hm,hl,he⟩

noncomputable def fuera (n : ℕ) := ley (fun m => ¬ m < 2^(19+n))

theorem perdida {n : ℕ} {v : ℝ} (hv : Record.Fraction (19+n) v) :
    fuera n < 1-v := by
  obtain ⟨p,hp,hd⟩ := masa hv
  rw [exacta_altura] at hd
  rw [determina hd (limite _)] at hp
  unfold fuera
  linarith only [hp,complemento (fun m => m < 2^(19+n))]

theorem acumulada (n : ℕ) : (∑ m ∈ recorte n, atomo m) + fuera n = 1 := by
  rw [← finita, misma (fun _ hm => en_recorte hm n)]
  exact complemento _

noncomputable def parcial (n : ℕ) (F : ℕ → Prop) : ℝ :=
  ∑ m ∈ (recorte n).filter F, atomo m

theorem parcial_ley (n : ℕ) (F : ℕ → Prop) :
    parcial n F = ley (fun m => F m ∧ m < 2^(19+n)) := by
  rw [parcial,← finita]
  exact misma fun _ hm => by rw [mem_filter, en_recorte hm, and_comm]

theorem error (n : ℕ) (F : ℕ → Prop) :
    0 ≤ ley F - parcial n F ∧ ley F - parcial n F ≤ fuera n := by
  rw [parcial_ley,separar F (fun m => m < 2^(19+n)),add_sub_cancel_left]
  exact ⟨no_neg _,mon fun _ _ h => h.2⟩

theorem carga_parcial {r : ℕ} (hr : r ∈ padres) (n : ℕ) :
    (∃ p, Ceiling.CommonDensity (Marca MF r) p ∧
      0 ≤ p - parcial n (fun m => m%MF = r) ∧
      p - parcial n (fun m => m%MF = r) ≤ fuera n) :=
  ⟨carga r,marca hr,error n _⟩

def Corta (n : ℕ) (F : ℕ → Prop) : Prop :=
  ∀ m ∈ recorte n, F m → Menor m

theorem cero_parcial (n : ℕ) (F : ℕ → Prop) : parcial n F = 0 ↔ Corta n F := by
  rw [parcial_ley,nula]
  constructor
  · intro h m hm hf
    by_contra hn
    have hp : 0 < m := by
      have : m ∈ lista n := (mem_filter.mp hm).1
      rw [lista,mem_insert] at this
      rcases this with e|he
      · omega
      obtain ⟨r,hr,h⟩ := mem_biUnion.mp he
      obtain ⟨t,_,ht⟩ := mem_image.mp h
      have := (en_rango hr).1
      unfold Cota.inicio at ht
      omega
    exact h m ((sin_menor hp).mpr hn) ⟨hf,(mem_filter.mp hm).2⟩
  · rintro h m hm ⟨hf,hl⟩
    exact (sin_menor hm.1).mp hm (h m ((en_recorte hm n).mpr hl) hf)

theorem reduccion_por_padre {n r : ℕ} {v : ℝ} (hv : Record.Fraction (19+n) v)
    (h : Corta n (fun m => m%MF = r)) : carga r < 1-v := by
  have he := (error n (fun m => m%MF = r)).2
  rw [(cero_parcial _ _).mpr h,sub_zero] at he
  exact he.trans_lt (perdida hv)

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem familias552 : #(lista 533) < 2^514 ∧
    ∃ p, 999009490 / 1000000000 < p ∧ Ceiling.CommonDensity (Junta 533) p :=
  ⟨(tope _).trans_lt (by decide +kernel), masa (n:=533) Capas.visita552⟩

theorem uniforme552 : ∀ F : ℕ → Prop,
    0 ≤ ley F - parcial 533 F ∧ ley F - parcial 533 F < 990510 / 1000000000 := by
  intro F
  refine ⟨(error _ _).1,(error _ _).2.trans_lt ?_⟩
  have hp := perdida (n:=533) Capas.visita552
  norm_num at hp ⊢
  exact hp

theorem uniforme640 : ∀ F : ℕ → Prop,
    0 ≤ ley F - parcial 621 F ∧ ley F - parcial 621 F < 310487 / 1000000000 := by
  intro F
  refine ⟨(error _ _).1,(error _ _).2.trans_lt ?_⟩
  have hp := perdida (n:=621) Capas.visita640
  norm_num at hp ⊢
  exact hp

#print axioms perdida
#print axioms acumulada
#print axioms error
#print axioms carga_parcial
#print axioms cero_parcial
#print axioms reduccion_por_padre
#print axioms familias552
#print axioms uniforme552
#print axioms uniforme640
end Raices
