/- El coste del autómata es el mínimo exacto de tramos en el atajo. -/
import AutomataCamaleonas

namespace Camaleonas
open Salidas TresUnos CambiosFantasma
open PuenteFases (F)

def bits : Nat → Nat → Palabra
  | 0,_ => []
  | l+1,x => bit x :: bits l (T x)

def eco : Nat → Nat → Palabra
  | 0,_ => []
  | l+1,g => bit g :: eco l (F g)

def texto : List Tramo → Palabra
  | [] => []
  | c::cs => eco c.l c.g ++ texto cs

theorem bits_largo (l x : Nat) : (bits l x).length=l := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => simp [bits,ih]

theorem eco_largo (l g : Nat) : (eco l g).length=l := by
  induction l generalizing g with
  | zero => rfl
  | succ l ih => simp [eco,ih]

theorem largo (cs : List Tramo) : (texto cs).length=pasos cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [texto,pasos,eco_largo,ih]

theorem separar (i j x : Nat) : bits (i+j) x=bits i x ++ bits j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [bits,iterar]
  | succ i ih => rw [Nat.succ_add,bits,bits,iterar,ih,List.cons_append]

theorem acuerdan (l x g : Nat) : Sigue l x g ↔ bits l x=eco l g := by
  induction l generalizing x g with
  | zero => simp [Sigue,bits,eco]
  | succ l ih =>
    rw [Sigue,bits,eco,List.cons.injEq,ih]
    have : (x%2=g%2) = (bit x=bit g) := by simp [bit]; omega
    rw [this]

theorem leer (x : Nat) (cs : List Tramo) :
    Imitacion x cs ↔ bits (pasos cs) x=texto cs := by
  induction cs generalizing x with
  | nil => simp [Imitacion,bits,pasos,texto]
  | cons c cs ih =>
    rw [Imitacion,acuerdan,ih,pasos,separar,texto]
    constructor
    · rintro ⟨a,b⟩; rw [a,b]
    intro h
    have he := List.append_inj_left h (by rw [bits_largo,eco_largo])
    rw [he,List.append_cancel_left_eq] at h
    exact ⟨he,h⟩

theorem continuar {s : Estado} {g : Nat} (hg : g ∈ opciones s) (l : Nat) :
    coste s (eco l g) = 0 := by
  induction l generalizing s g with
  | zero => rfl
  | succ l ih =>
    obtain ⟨ha,hb,hc,_⟩ := reglas s (bit g)
    have hn : cobra s (bit g) ≠ 1 := fun h => hb.mp h g hg rfl
    have hh := hc g (antes s (bit g) g hg rfl) rfl
    rw [eco,coste,ih hh]
    omega

theorem minimo {cs : List Tramo} (hv : Valida cs) : R (texto cs) ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    obtain ⟨hp,hg⟩ := hv c (by simp)
    have ht := ih (fun z hz => hv z (by simp [hz]))
    rw [texto,List.length_cons]
    apply Nat.le_trans (juntar_palabras _ _).2
    have h : R (eco c.l c.g) = 1 := by
      have hc : cobra 0 (bit c.g) = 1 := by cases bit c.g <;> rfl
      have he := (reglas 0 (bit c.g)).2.2.1 c.g (by rw [origen,if_pos hc]; exact hg) rfl
      rw [show c.l=c.l-1+1 by omega,eco,R,coste,continuar he,hc]
    omega

def Resto (s : Estado) (w : Palabra) (k : Nat) :=
  ∃ cs, Valida cs ∧ cs.length=k ∧ (w=texto cs ∨
     ∃ g ∈ opciones s, ∃ l, 0<l ∧ w=eco l g ++ texto cs)

theorem cubrir (w : Palabra) (s : Estado) : Resto s w (coste s w) := by
  induction w generalizing s with
  | nil => exact ⟨[],by simp [Valida],rfl,.inl rfl⟩
  | cons b w ih =>
    obtain ⟨cs,hv,hl,hw⟩ := ih (avanza s b)
    have hx : ∃ g ∈ origen s b, ∃ l, 0<l ∧ b::w=eco l g ++ texto cs := by
      rcases hw with h|⟨z,hz,u,_,h⟩
      · have hn := (reglas s b).2.2.2.2.1
        obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨g,hg,hb,_⟩ := (reglas s b).2.2.2.1 z hz
        exact ⟨g,hg,1,by decide,by simp [eco,hb,h]⟩
      · obtain ⟨g,hg,hb,hf⟩ := (reglas s b).2.2.2.1 z hz
        exact ⟨g,hg,u+1,by omega,by rw [eco,hb,hf,h,List.cons_append]⟩
    obtain ⟨g,hg,l,hp,he⟩ := hx
    rw [coste]
    by_cases h : cobra s b=1
    · rw [origen,if_pos h] at hg
      refine ⟨⟨l,g⟩::cs,?_,by rw [List.length_cons]; omega,.inl he⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨hp,hg⟩
      · exact hv c hc
    · rw [origen,if_neg h] at hg
      have := (reglas s b).1
      exact ⟨cs,hv,by omega,.inr ⟨g,hg,l,hp,he⟩⟩

theorem optimo (w : Palabra) : ∃ cs, Valida cs ∧ cs.length=R w ∧ w=texto cs := by
  obtain ⟨cs,hv,hl,h⟩ := cubrir w 0
  rcases h with he|⟨g,hg,_⟩
  · exact ⟨cs,hv,hl,he⟩
  · exact False.elim (List.not_mem_nil hg)

theorem precio (j x m : Nat) : R (bits j x) ≤ m ↔
    ∃ cs, Valida cs ∧ cs.length≤m ∧ pasos cs=j ∧ Imitacion x cs := by
  constructor
  · intro h
    obtain ⟨cs,hv,hc,he⟩ := optimo (bits j x)
    have hj := congrArg List.length he
    rw [bits_largo,largo] at hj
    exact ⟨cs,hv,by omega,hj.symm,(leer x cs).mpr (by rw [←hj,he])⟩
  · rintro ⟨cs,hv,hl,hj,hi⟩
    rw [←hj,(leer x cs).mp hi]
    exact Nat.le_trans (minimo hv) hl

theorem realizar_bits (w : Palabra) : Progresion w.length (fun x => bits w.length x=w) := by
  induction w with
  | nil => exact ⟨1,by decide,fun _ => rfl⟩
  | cons b w ih =>
    let g := if b then 1 else 0
    obtain ⟨n,hn,hu⟩ := retroceso ih g
    rw [List.length_cons]
    refine ⟨n,hn,fun u => ?_⟩
    obtain ⟨hp,ht⟩ := hu u
    rw [bits,ht,bit,hp]
    cases b <;> rfl

#print axioms optimo
#print axioms precio
#print axioms realizar_bits
end Camaleonas
