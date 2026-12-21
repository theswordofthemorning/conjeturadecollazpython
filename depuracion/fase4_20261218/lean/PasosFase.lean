import SumaBandas

/- Los coeficientes de la ventana son racionales. Se puede pasar
   de cualquier exponente admisible a otro en 13606 pasos o menos. -/
namespace PasosFase
open Finset Salidas PrimeraAfin CuentaRamas PanelAfin LeyAfin BandasPrecio
open scoped Classical
set_option exponentiation.threshold 23000
variable {a b m k J H : ℕ} {s : Finset ℕ}

theorem arranque : Fase 277 := ⟨439,by decide,by decide⟩

theorem adelante (lo : 10241*2^a < 10000*3^b)
    (hi : 1000000*3^b ≤ 1024254*2^a) : Fase (b+665) := by
  have p : (2:ℕ)^1054 < 3^665 := by decide
  have q : 1024254*(3:ℕ)^665 ≤ 1024300*2^1054 := by decide
  refine ⟨a+1054,?_,?_⟩
  · rw [pow_add,pow_add]
    have e := Nat.mul_lt_mul_of_pos_right lo (show 0<(2:ℕ)^1054 by positivity)
    have f := Nat.mul_le_mul_left (10000*3^b) p.le
    linarith only [e,f]
  · rw [pow_add,pow_add]
    have e := Nat.mul_le_mul_right (3^665) hi
    have f := Nat.mul_le_mul_left (2^a) q
    linarith only [e,f]

theorem retroceso (lo : 1024254*2^a < 1000000*3^b)
    (hi : 10000*3^b ≤ 10243*2^a) : Fase (b+13606) := by
  have p : 1024100*(2:ℕ)^21565 ≤ 1024254*3^13606 := by decide
  have q : (3:ℕ)^13606 < 2^21565 := by decide
  refine ⟨a+21565,?_,?_⟩
  · rw [pow_add,pow_add]
    have e := Nat.mul_lt_mul_of_pos_right lo (show 0<(3:ℕ)^13606 by positivity)
    have f := Nat.mul_le_mul_left (2^a) p
    linarith only [e,f]
  · rw [pow_add,pow_add]
    have e := Nat.mul_le_mul_right (3^13606) hi
    have f := Nat.mul_le_mul_left (10243*2^a) q.le
    linarith only [e,f]

theorem siguiente (hb : Fase b) : Fase (b+665) ∨ Fase (b+13606) := by
  obtain ⟨a,lo,hi⟩ := hb
  rcases le_or_gt (1000000*3^b) (1024254*2^a) with h|h
  · exact Or.inl (adelante lo h)
  · exact Or.inr (retroceso h hi)

theorem desde (k : ℕ) : ∃ b, k<b ∧ b≤k+13606 ∧ Fase b := by
  induction k with
  | zero => exact ⟨277,by decide,by decide,arranque⟩
  | succ k ih =>
    obtain ⟨b,lo,hi,f⟩ := ih
    by_cases u : k+1<b
    · exact ⟨b,u,by omega,f⟩
    rcases siguiente f with g|g
    · exact ⟨b+665,by omega,by omega,g⟩
    · exact ⟨b+13606,by omega,by omega,g⟩

theorem tantas (k n : ℕ) :
    ∃ s : Finset ℕ, #s=n ∧ ∀ b∈s, k<b ∧ b≤k+13606*n ∧ Fase b := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,c,h⟩ := ih
    obtain ⟨b,u,v,f⟩ := desde (k+13606*n)
    have no : b∉s := fun z => u.not_ge (h b z).2.1
    refine ⟨insert b s,by rw [card_insert_of_notMem no,c],?_⟩
    intro d hd
    rcases mem_insert.mp hd with a|a
    · exact ⟨by omega,by omega,a.symm ▸ f⟩
    · obtain ⟨p,q,r⟩ := h d a
      exact ⟨p,by omega,r⟩

def Filas (m : ℕ) := (m+19)/20

def Elegido (m : ℕ) (s : Finset ℕ) :=
  #s=Filas m ∧ ∀ b∈s, 0<b ∧ Fase b

def Exito (m : ℕ) (s : Finset ℕ) :=
  ∃ H J, #s*3^J < 2*PanelAfin.total m H J (3^J) 0 s

theorem hay (m : ℕ) : ∃ s, Elegido m s ∧ ∀ b∈s, b≤13606*Filas m := by
  obtain ⟨s,n,h⟩ := tantas 0 (Filas m)
  exact ⟨s,⟨n,fun b hb => ⟨(h b hb).1,(h b hb).2.2⟩⟩,
    fun b hb => (h b hb).2.1.trans (by omega)⟩

theorem si_lleno (h : 0< #s)
    (p : ∀ b∈s, ∀ t, PasaFila m b H J t) : Exito m s := by
  have v : PanelAfin.total m H J (3^J) 0 s= #s*3^J := by
    unfold PanelAfin.total
    trans ∑ _b ∈ s, 3^J
    · apply sum_congr rfl
      intro b hb
      simp [casos,lista,p b hb]
    · simp
  refine ⟨H,J,?_⟩
  rw [v]
  have x : 0< #s*3^J := by positivity
  omega

theorem completa (hm : 0<m) (e : Elegido m s)
    (p : ∀ b∈s, ∀ t, PasaFila m b H J t) : Exito m s := by
  have c := e.1
  unfold Filas at c
  exact si_lleno (by omega) p

theorem vuelve (alto : Altos) (hm : 2^71≤m) (e : Elegido m s)
    (p : Exito m s) : Tiene m := by
  obtain ⟨H,J,g⟩ := p
  have c := e.1
  unfold Filas at c
  exact ⟨H,J,SumaBandas.mayoria alto hm e.2 dvd_rfl (by omega) g⟩

theorem exacto (alto : Altos) (hm : 2^71≤m) :
    Tiene m ↔ ∃ s, Elegido m s ∧ Exito m s := by
  constructor
  · intro p
    obtain ⟨H,J,K,f⟩ := llenado p
    obtain ⟨s,c,h⟩ := tantas K (Filas m)
    have e : Elegido m s := ⟨c,by
      intro b hb
      obtain ⟨a,_,p⟩ := h b hb
      exact ⟨by omega,p⟩⟩
    exact ⟨s,e,completa (by omega) e (H:=H) (J:=J)
      (fun b hb => f b (h b hb).1.le)⟩
  · rintro ⟨s,e,g⟩
    exact vuelve alto hm e g

theorem si_llega (hm : 3≤m) (hs : 0< #s) (e : ∀ b∈s, 0<b)
    (p : Mayoria.Llega m) : Exito m s := by
  have h : ∃ i, ∃ d, iterar d 1=iterar i m := by
    obtain ⟨i,h⟩ := p
    exact ⟨i,0,h.symm⟩
  let i := Nat.find h
  have ad : Admite m i 1 := by
    intro u hu j _ eq
    obtain ⟨d,f⟩ := Nat.find_spec h
    apply Nat.find_min h hu
    exact ⟨d+j,by rw [Salidas.sumar,f,←Salidas.sumar];exact eq⟩
  obtain ⟨d,f⟩ := Nat.find_spec h
  have small : ∃ D≤1, Inicial D 1 ∧ iterar D 1=iterar i m := by
    rw [show iterar i m=iterar d 1 from f.symm]
    rcases Mayoria.alterna d with v|v
    · exact ⟨0,by omega,by intro j hj;omega,v.symm⟩
    · refine ⟨1,by omega,?_,v.symm⟩
      intro j hj
      rw [show j=0 by omega]
      decide
  obtain ⟨D,hd,ini,q⟩ := small
  apply si_lleno hs (H:=i) (J:=1)
  intro b hb
  have lo := e b hb
  have z := Cota.tope D 1
  exact alza (by decide) (by omega) q ini ad le_rfl hd (by omega)

theorem llega (hm : 3≤m) (e : Elegido m s) (p : Mayoria.Llega m) : Exito m s := by
  have c := e.1
  unfold Filas at c
  exact si_llega hm (by omega) (fun b hb => (e.2 b hb).1) p

end PasosFase
#print axioms PasosFase.siguiente
#print axioms PasosFase.hay
#print axioms PasosFase.exacto
#print axioms PasosFase.llega
