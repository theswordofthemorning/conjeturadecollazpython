import Avocetas
import ColaCeros

/-!
Ratón, Vicuñas y Avocetas. Se añaden tres pruebas a las cuatro elementales
de ElMismoEntero. Los tres enunciados de admisibilidad son incondicionales.
Separamos los predicados de los algoritmos para evaluarlos.
-/
namespace Vicunas.Navidad

/-- Conectividad no dirigida al admitir las flechas de fuentes 1,...,s. -/
inductive Enlace (s : ℕ) : ℕ → ℕ → Prop where
  | refl (x) : Enlace s x x
  | paso (x) (p : 0 < x) (h : x ≤ s) : Enlace s x (T x)
  | sim {x y} : Enlace s x y → Enlace s y x
  | unir {x y z} : Enlace s x y → Enlace s y z → Enlace s x z

def Red (s x : ℕ) := ∃ y, 0 < y ∧ y < x ∧ Enlace s x y

theorem ampliar_red {s t x y : ℕ} (p : s ≤ t) (h : Enlace s x y) :
    Enlace t x y := by
  induction h with
  | refl x => exact .refl x
  | paso x l r => exact .paso x l (le_trans r p)
  | sim _ a => exact .sim a
  | unir _ _ a b => exact .unir a b

theorem camina {s x y : ℕ} (h : Enlace s x y) :
    ∃ i j, iterar i x = iterar j y := by
  induction h with
  | refl x => exact ⟨0,0,rfl⟩
  | paso x _ _ => exact ⟨1,0,rfl⟩
  | sim _ a =>
    obtain ⟨i,j,e⟩ := a
    exact ⟨j,i,e.symm⟩
  | unir _ _ a b =>
    obtain ⟨i,j,e⟩ := a
    obtain ⟨u,v,f⟩ := b
    exact ⟨i+u,v+j,by rw [sumar,e,← sumar,Nat.add_comm j u,sumar u,f,sumar]⟩

theorem trazo {x : ℕ} (p : 0 < x) (j : ℕ) : ∃ s, Enlace s x (iterar j x) := by
  induction j with
  | zero => exact ⟨0,.refl _⟩
  | succ j ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨max s (iterar j x), .unir (ampliar_red (le_max_left _ _) h)
      (.paso _ (positivo p j) (le_max_right _ _))⟩

theorem red : Admisible Red := by
  constructor
  · rintro s t x _ l ⟨y,p,r,h⟩
    exact ⟨y,p,r,ampliar_red l h⟩
  · intro x p h
    obtain ⟨j,e⟩ := h x p le_rfl
    obtain ⟨s,a⟩ := trazo (show 0 < x by omega) j
    exact ⟨s,1,by omega,by omega,e ▸ a⟩
  · rintro s x _ ⟨y,p,r,h⟩
    exact ⟨y,p,r,camina h⟩

/-- La familia crece con paso 9*2^i. Los dos relojes y la pendiente del
    visitante están acotados por s. El intercepto se prueba entre 1 y x-1. -/
def Afin (s x : ℕ) :=
  ∃ i ≤ s, ∃ j ≤ s, ∃ b, 0 < b ∧ b < x ∧ ∃ B ≤ s,
  ∀ t, b + B*t < x + 9*2^i*t ∧
       iterar i (x + 9*2^i*t) = iterar j (b + B*t)

theorem paso_afin (v : ℕ) :
    ∃ c : ℕ, 0 < c ∧ c*v ≤ 2*T v ∧ ∀ t, T (v+2*t) = T v+c*t := by
  by_cases h : v%2=0
  · refine ⟨1,by decide,?_,?_⟩
    · simp only [T,h,ite_true]; omega
    · intro t
      simp only [T,show (v+2*t)%2=0 by omega,h,ite_true]; omega
  · refine ⟨3,by decide,?_,?_⟩
    · simp only [T,h,ite_false]; omega
    · intro t
      simp only [T,show (v+2*t)%2≠0 by omega,h,ite_false]; omega

theorem traslado (x i : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a*x ≤ 2^i * iterar i x ∧
        ∀ t, iterar i (x+2^i*t) = iterar i x + a*t := by
  induction i with
  | zero => exact ⟨1,by decide,by simp [iterar],by simp [iterar]⟩
  | succ i ih =>
    obtain ⟨a,pa,e,r⟩ := ih
    obtain ⟨c,pc,g,u⟩ := paso_afin (iterar i x)
    refine ⟨c*a,Nat.mul_pos pc pa,?_,?_⟩
    · calc
        c*a*x = c*(a*x) := by ring
        _ ≤ c*(2^i * iterar i x) := Nat.mul_le_mul_left _ e
        _ = 2^i*(c*iterar i x) := by ring
        _ ≤ 2^i*(2*T (iterar i x)) := Nat.mul_le_mul_left _ g
        _ = 2^(i+1)*iterar (i+1) x := by rw [iterar]; ring
    · intro t
      rw [iterar, pow_succ, Nat.mul_assoc, r,
        show a*(2*t)=2*(a*t) by ring,u,iterar,Nat.mul_assoc]

theorem afin : Admisible Afin := by
  constructor
  · rintro s t x _ h ⟨i,hi,j,hj,b,p,l,B,hB,e⟩
    exact ⟨i,le_trans hi h,j,le_trans hj h,b,p,l,B,le_trans hB h,e⟩
  · intro x p h
    obtain ⟨i,e⟩ := h x p le_rfl
    obtain ⟨a,pa,r,w⟩ := traslado x i
    rw [e,mul_one] at r
    have ag : a ≤ 2^i := by
      apply le_trans _ r
      simpa using Nat.mul_le_mul_left a (show 1 ≤ x by omega)
    refine ⟨max i (9*a),i,le_max_left _ _,0,Nat.zero_le _,1,by decide,by omega,
      9*a,le_max_right _ _,?_⟩
    intro t
    refine ⟨Nat.add_lt_add_of_lt_of_le (by omega)
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_left _ ag)),?_⟩
    rw [show 9*2^i*t=2^i*(9*t) by ring,w,e,iterar]
    ring
  · rintro s x _ ⟨i,_,j,_,b,p,l,B,_,u⟩
    exact ⟨b,p,l,i,j,by simpa using (u 0).2⟩

open IgualdadIdentitaria (MF)

/-- El ensayo de F4-59. Un éxito es la exclusión de un mínimo de clase. -/
def Criba (s x : ℕ) : Prop :=
  x%MF ∉ QuinceMenos.pendientes ∨ Letras.ciclo (x%MF) (x/MF) s = none

theorem desde_clasico (a n : ℕ) :
    ∃ i, iterar i n = T (IgualdadIdentitaria.camino a n) := by
  obtain ⟨i,e|e⟩ := ColaCeros.abreviado a n
  · exact ⟨i+1,by rw [iterar,mismo_mapa,e]⟩
  · refine ⟨i,?_⟩
    rw [mismo_mapa,← e]
    simp [T]

theorem a_menor {x : ℕ} (h : Precio.Baja x) : Menor x := by
  obtain ⟨y,p,l,a,b,e⟩ := h
  obtain ⟨i,u⟩ := desde_clasico a x
  obtain ⟨j,v⟩ := desde_clasico b y
  exact ⟨y,p,l,i,j,by rw [u,v,e]⟩

theorem criba : Admisible Criba := by
  constructor
  · intro s t x _ h a
    exact a.imp_right (fun e => ColaCeros.persiste e h)
  · intro x p h
    obtain ⟨i,e⟩ := h x p le_rfl
    rw [mismo_mapa] at e
    have v : Cota.inicio (x%MF) (x/MF) = x := Nat.mod_add_div x MF
    have a := QuinceMenos.adelante i x
    rw [e] at a
    obtain ⟨k,g⟩ := ColaCeros.cae (r:=x%MF) (t:=x/MF)
      (v.symm ▸ (IgualdadIdentitaria.llega_a_1_iff x).mpr a)
    exact ⟨k,Or.inr g⟩
  · intro s x p h
    apply a_menor
    by_cases f : x%MF ∈ QuinceMenos.pendientes
    · have u := (Raices.en_rango (Raices.esta f)).1
      have a := ColaCeros.familia (h.resolve_left (by exact not_not.mpr f)) u 0
      have v : Cota.inicio (x%MF) (x/MF) = x := Nat.mod_add_div x MF
      simpa only [mul_zero,add_zero,v] using a
    · exact QuinceMenos.salvo_pendientes x p f

theorem siete : Admisible Raiz ∧ Admisible Descenso ∧ Admisible Socio ∧
    Admisible Vecino ∧ Admisible Red ∧ Admisible Afin ∧ Admisible Criba :=
  ⟨raiz,descenso,socio,vecino,red,afin,criba⟩

theorem padres_y_avocetas (d : ℕ) :
    (Tramo Criba (d+1) → Parejas d) ∧ (Parejas d → Tramo Criba d) :=
  intercalacion criba d

#print axioms red
#print axioms traslado
#print axioms afin
#print axioms criba
#print axioms siete
#print axioms padres_y_avocetas

end Vicunas.Navidad
