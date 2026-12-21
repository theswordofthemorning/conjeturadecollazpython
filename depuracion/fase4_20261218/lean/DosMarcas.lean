import SeparaCeros

/- La segunda marca es el comienzo de un sufijo forzado. El origen
   de la otra palabra puede ser cualquier entero estrictamente negativo. -/
namespace TramoFinal

def marcas (a b : ℕ) (u : Pal) : Pal := false :: (I a ++ false :: (I b ++ u))

def espera (u : Pal) : ℕ := 12*(ceros u+2)

theorem distingue {u v : Pal} {a b z : ℕ}
    (ha : espera u ≤ a) (hb : 3*ceros u ≤ b)
    (hl : (marcas a b u).length = v.length)
    (he : aporte (marcas a b u) + 3^unos v * z = aporte v) :
    ∃ p : Pal, p.length = a+1 ∧ v = p ++ (false :: (I b ++ u)) := by
  let q := ceros u+2
  let y := false :: (I b ++ u)
  have cn : ceros (marcas a b u) = q := by simp [marcas,ceros,q]
  have h₀ : 3^unos (marcas a b u) ≤ aporte (marcas a b u) := by
    simp only [marcas,unos,aporte]
    omega
  have hp := pocos_ceros hl h₀ (le_trans (Nat.le_add_right _ _) he.le)
  rw [cn] at hp
  change 12*q ≤ a at ha
  have vm : q ≤ v.length := by simp [←hl,marcas]; omega
  obtain ⟨v₀,v₁,e₁,k⟩ := primer_tramo v vm
  obtain ⟨e,t,e₂,ht,hc⟩ := corte v₁
  let r := v₀++e
  have ev : v = r++t := by rw [e₁,e₂];simp [r]
  have rL : r.length = q+e.length := by simp [r,k]
  rw [e₁,e₂,ceros_suma,ceros_suma] at hp
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show r.length ≠ 0 by unfold q at rL; omega)
  have h₁ : d + 3*ceros t ≤ a := by omega
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le (show d ≤ a by omega)
  have h₂ : marcas a b u = (false::I d)++(I L++y) := by
    unfold marcas
    rw [hL,I_suma,List.cons_append]
    simp [y]
  have h₃ : (false::I d).length = r.length := by simp [hd]
  rw [h₂,ev] at hl he
  have h₄ : (I L++y).length=t.length := by
    simpa only [List.length_append,h₃,Nat.add_right_inj] using hl
  have h₅ : unos t ≤ d+unos (I L++y) := by
    have l := largo t
    have m := largo (I L++y)
    have c : ceros (I L++y)+1 = q := by simp [y,q,ceros]
    omega
  have hbajo := bajo_el_modulo h₄ (by omega : 3*ceros t ≤ L)
  obtain ⟨aj,ap⟩ := separar_negativo h₃ h₅ hbajo ht he
  have hs : I L ++ y = t := racha_doble L hb h₄ (compara h₃ ap) aj
  exact ⟨r++I L,by rw [List.length_append,largo_I];omega,by rw [ev,←hs]; simp only [r,y,List.append_assoc]⟩

end TramoFinal

#print axioms TramoFinal.distingue
