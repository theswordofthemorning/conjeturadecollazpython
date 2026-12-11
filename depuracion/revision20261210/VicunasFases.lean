import VicunasMenores

namespace VicunasFases

/-- Magnitud del atajo aplicado a un modelo negativo. -/
def F (n : ℕ) : ℕ := if n%2 = 0 then n/2 else (3*n-1)/2

def sitio : ℕ → ℕ → ℕ
  | 0, z => z
  | n+1, z => F (sitio n z)

def peso : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, z => peso n z + sitio n z % 2

theorem paso_inferior (x : ℕ) (h : x%2=1 → 7 ≤ x) :
    20^(x%2)*x ≤ 2*7^(x%2)*F x := by
  rcases (show x%2=0 ∨ x%2=1 by omega) with hp | hp
  · simp [F,hp]; omega
  · have := h hp
    simp [F,hp]; omega

theorem paso_superior (x : ℕ) (h : x%2=1 → x ≤ 7) :
    2*7^(x%2)*F x ≤ 20^(x%2)*x := by
  rcases (show x%2=0 ∨ x%2=1 by omega) with hp | hp
  · simp [F,hp]; omega
  · have := h hp
    simp [F,hp]; omega

theorem producto_inferior (z n : ℕ) (h : ∀ k<n, sitio k z%2=1 → 7 ≤ sitio k z) :
    20^(peso n z)*z ≤ 2^n*7^(peso n z)*sitio n z := by
  induction n with
  | zero => simp [peso,sitio]
  | succ n ih =>
    have ha := ih (fun k hk => h k (by omega))
    have hb := paso_inferior _ (h n (by omega))
    simp only [peso, sitio, pow_add, pow_succ]
    calc
      _ = 20^(sitio n z % 2)*(20^(peso n z)*z) := by ring
      _ ≤ 20^(sitio n z % 2)*(2^n*7^(peso n z)*sitio n z) := Nat.mul_le_mul_left _ ha
      _ = (2^n*7^(peso n z))*(20^(sitio n z % 2)*sitio n z) := by ring
      _ ≤ (2^n*7^(peso n z))*(2*7^(sitio n z % 2)*F (sitio n z)) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring

theorem producto_superior (z n : ℕ) (h : ∀ k<n, sitio k z%2=1 → sitio k z ≤ 7) :
    2^n*7^(peso n z)*sitio n z ≤ 20^(peso n z)*z := by
  induction n with
  | zero => simp [peso,sitio]
  | succ n ih =>
    have ha := ih (fun k hk => h k (by omega))
    have hb := paso_superior _ (h n (by omega))
    simp only [peso, sitio, pow_add, pow_succ]
    calc
      _ = (2^n*7^(peso n z))*(2*7^(sitio n z % 2)*F (sitio n z)) := by ring
      _ ≤ (2^n*7^(peso n z))*(20^(sitio n z % 2)*sitio n z) := Nat.mul_le_mul_left _ hb
      _ = 20^(sitio n z % 2)*(2^n*7^(peso n z)*sitio n z) := by ring
      _ ≤ 20^(sitio n z % 2)*(20^(peso n z)*z) := Nat.mul_le_mul_left _ ha
      _ = _ := by ring

theorem origen_en_el_primer_contacto (z c n : ℕ)
    (hz : ∀ k<n, sitio k z%2=1 → 7 ≤ sitio k z)
    (hc : ∀ k<n, sitio k c%2=1 → sitio k c ≤ 7)
    (hw : peso n z = peso n c) (hy : sitio n z = sitio n c) : z ≤ c := by
  have a := producto_inferior z n hz
  have b := producto_superior c n hc
  rw [hw,hy] at a
  exact Nat.le_of_mul_le_mul_left (a.trans b) (by positivity)

def ciclo (x : ℕ) : Prop := x=5 ∨ x=7 ∨ x=10

def pequenos (x : ℕ) : Prop := x=1 ∨ x=2 ∨ x=3 ∨ x=4

theorem ciclo_cerrado (x : ℕ) (h : ciclo x) : ciclo (F x) := by
  rcases h with rfl|rfl|rfl <;> unfold ciclo <;> decide +kernel

theorem pequenos_cerrados (x : ℕ) (h : pequenos x) : pequenos (F x) := by
  rcases h with rfl|rfl|rfl|rfl <;> unfold pequenos <;> decide +kernel

theorem propagar {P : ℕ → Prop} (h : ∀ x, P x → P (F x)) (z k n : ℕ)
    (hkn : k ≤ n) (hk : P (sitio k z)) : P (sitio n z) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction l with
  | zero => exact hk
  | succ l ih => exact h _ ih

theorem ciclo_inyectivo {x y : ℕ} (hx : ciclo x) (hy : ciclo y) (h : F x=F y) : x=y := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp_all [F]

theorem ningun_origen_mayor (z c n : ℕ) (hc : ciclo c)
    (hy : sitio n z = sitio n c) (hw : peso n z = peso n c) : z ≤ c := by
  have ciclo_c (k : ℕ) : ciclo (sitio k c) := propagar ciclo_cerrado c 0 k (by omega) hc
  induction n with
  | zero => simpa [sitio] using hy.le
  | succ n ih =>
    by_cases hz : ciclo (sitio n z)
    · have he := ciclo_inyectivo hz (ciclo_c n) hy
      apply ih he
      simpa [peso,he] using hw
    · apply origen_en_el_primer_contacto z c (n+1) _ _ hw hy
      · intro k hk ho
        by_contra! hmal
        have hcasos : sitio k z = 1 ∨ sitio k z = 3 ∨ sitio k z = 5 := by omega
        have hno : ¬ pequenos (sitio k z) := by
          intro h
          have hp := propagar pequenos_cerrados z k (n+1) (by omega) h
          rw [hy] at hp
          have hc' := ciclo_c (n+1)
          unfold ciclo at hc'
          unfold pequenos at hp
          omega
        rcases hcasos with h|h|h
        · exact hno (Or.inl h)
        · exact hno (Or.inr (Or.inr (Or.inl h)))
        · exact hz (propagar ciclo_cerrado z k n (by omega) (Or.inl h))
      · intro k _ ho
        have hk := ciclo_c k
        unfold ciclo at hk
        omega

theorem fases_cortas :
    sitio 3 5 = 5 ∧ sitio 3 7 = 7 ∧ sitio 3 10 = 10 ∧
    sitio 5 9 = sitio 5 10 ∧ peso 5 9 = peso 5 10 ∧
    sitio 4 9 ≠ sitio 4 10 ∧ sitio 4 6 = 1 ∧ sitio 3 8 = 1 := by decide +kernel

theorem margenes_ventana : (3:ℕ)^5 < 2^8 ∧ (9:ℕ)*981^120 < 1000^120 := by decide +kernel

-- Clasificación finita después de 90 pasos para el cierre con cinco divisiones.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem siete_vecinos_en_la_base : ∀ z : Fin 76, 5 < z.val →
    (((sitio 90 z.val = 7 ∧ peso 90 z.val+1=60) ∨
     (sitio 90 z.val = 5 ∧ (peso 90 z.val=60 ∨ peso 90 z.val+2=60))) ↔
    z.val ∈ ([18,19,20,35,36,38,40] : List ℕ)) := by
  decide +kernel

theorem testigo_al_doble (k : ℕ) :
    VicunasMenores.I 5 (64*k+47) = 2*(81*k+60)+1 ∧
    64*k+47 < 81*k+60 := by
  have a : VicunasMenores.T (64*k+47) = 96*k+71 := by unfold VicunasMenores.T; split <;> omega
  have b : VicunasMenores.T (96*k+71) = 144*k+107 := by unfold VicunasMenores.T; split <;> omega
  have c : VicunasMenores.T (144*k+107) = 216*k+161 := by unfold VicunasMenores.T; split <;> omega
  have d : VicunasMenores.T (216*k+161) = 324*k+242 := by unfold VicunasMenores.T; split <;> omega
  have e : VicunasMenores.T (324*k+242) = 162*k+121 := by unfold VicunasMenores.T; split <;> omega
  simp only [VicunasMenores.I,a,b,c,d,e]
  omega

theorem altura_en_quinta : (8:ℕ)^30 * 32 < 9^30 ∧ 9^29 < 8^29*32 := by decide +kernel

theorem millonesima_a_trescientos :
    (1000000:ℕ)*3*13*45^2*49^600 < 3001*14^2*50^600 ∧
    (1000000:ℕ)*60*49^600 < 3001*50^600 := by decide +kernel

end VicunasFases

#print axioms VicunasFases.paso_inferior
#print axioms VicunasFases.paso_superior
#print axioms VicunasFases.origen_en_el_primer_contacto
#print axioms VicunasFases.ningun_origen_mayor
#print axioms VicunasFases.fases_cortas
#print axioms VicunasFases.margenes_ventana

#print axioms VicunasFases.siete_vecinos_en_la_base
#print axioms VicunasFases.testigo_al_doble
#print axioms VicunasFases.altura_en_quinta

#print axioms VicunasFases.millonesima_a_trescientos
