import PanelAfin

/- Un socio del origen basta para superar todas las filas altas.
   En el sentido recíproco se recupera un socio con plazos acotados.
   Se usa la ley en el mapa clásico sólo al final. -/
namespace LeyAfin
open Finset Salidas Reinicios Cota CuentaRamas CitasProporcionales
open CuentaAfin PrimeraAfin PanelAfin IgualdadIdentitaria
open scoped Classical
variable {m H J h D r N A B a : ℕ} {s : Finset ℕ}

def Tiene (m : ℕ) := ∃ H J, Menor m H J

def Llenas (m : ℕ) := ∃ H J K, ∀ b≥K, ∀ t, PasaFila m b H J t

def Bloque (m a : ℕ) := Ico (a+1) (a+1+(m+3))

def Test (m a : ℕ) : Prop :=
  ∃ H J, (m+3)*3^J < 2*total m H J (3^J) 0 (Bloque m a)

theorem alza (hr : 0<r) (lo : r<m) (e : iterar D r=iterar h m)
    (ini : Inicial D r) (ad : Admite m h J) (hh : h≤H) (hd : D≤J)
    (hb : peso D r≤peso h m+B) (t : ℕ) : PasaFila m B H J t := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hb
  let v := 3^k*(2^(H-h)*t)
  refine ⟨h,hh,ad,D,hd,r+2^D*v,by omega,?_,?_,?_⟩
  · rw [Mayoria.prolonga,desplaza hh,(alzar _ _ _).1,e,hk,pow_add,mul_assoc]
  · rw [←e]
    exact (traduccion D r v).mpr ini
  · exact (directa (v:=v) rfl e).mpr lo

theorem llenado (h : Tiene m) : Llenas m := by
  have e : ∃ i, ∃ r, 0<r ∧ r<m ∧ ∃ d, iterar d r=iterar i m := by
    obtain ⟨_,_,r,a,b,i,_,d,_,p⟩ := h
    exact ⟨i,r,a,b,d,p⟩
  let i := Nat.find e
  obtain ⟨r,hr,lo,g⟩ := Nat.find_spec e
  let d := Nat.find g
  have f : iterar d r=iterar i m := Nat.find_spec g
  have ini : Inicial d r := by
    intro j hj he
    exact Nat.find_min g hj (he.trans f)
  have ad (J : ℕ) : Admite m i J := by
    intro u hu j _ eq
    apply Nat.find_min e hu
    exact ⟨r,hr,lo,d+j,by rw [Salidas.sumar,f,←Salidas.sumar];exact eq⟩
  exact ⟨i,d,peso d r,fun _ hb => alza hr lo f ini (ad d) le_rfl le_rfl (by omega)⟩

theorem cardinal (m a : ℕ) : #(Bloque m a)=m+3 := by
  simp [Bloque]

theorem lleno (h : ∀ b∈Bloque m a, ∀ t, PasaFila m b H J t) : Test m a := by
  have v : total m H J (3^J) 0 (Bloque m a)=(m+3)*3^J := by
    unfold PanelAfin.total
    trans ∑ _b ∈ Bloque m a, 3^J
    · apply sum_congr rfl
      intro b hb
      simp [casos,lista,h b hb]
    · simp [cardinal]
  refine ⟨H,J,?_⟩
  rw [v]
  have : 0<(m+3)*3^J := by positivity
  omega

theorem retorno (hm : 3≤m) (e : Test m a) : Tiene m := by
  obtain ⟨H,J,z⟩ := e
  have pos : ∀ b∈Bloque m a, 0<b := by
    intro b hb
    exact Nat.lt_of_lt_of_le (by omega : 0<a+1) (mem_Ico.mp hb).1
  exact ⟨H,J,localiza hm pos dvd_rfl z⟩

theorem exacta (hm : 3≤m) : Tiene m ↔ ∃ a, Test m a := by
  constructor
  · intro hh
    obtain ⟨H,J,K,e⟩ := llenado hh
    exact ⟨K,lleno (H:=H) (J:=J) fun b hb =>
      e b (le_trans (by omega : K≤K+1) (mem_Ico.mp hb).1)⟩
  · rintro ⟨_,e⟩
    exact retorno hm e

theorem plena (hm : 3≤m) : Tiene m ↔ Llenas m := by
  refine ⟨llenado,?_⟩
  rintro ⟨H,J,K,e⟩
  exact (exacta hm).mpr ⟨K,lleno (H:=H) (J:=J) fun b hb =>
    e b (le_trans (by omega : K≤K+1) (mem_Ico.mp hb).1)⟩

theorem desde_uno (hm : 3≤m) (h : LlegaA1 m) (a : ℕ) : Test m a := by
  have e : ∃ i, ∃ d, iterar d 1=iterar i m := by
    obtain ⟨i,e⟩ := h
    obtain ⟨k,b|b⟩ := ColaCeros.abreviado i m
    · exact ⟨k,0,(b.trans e).symm⟩
    · omega
  let i := Nat.find e
  have ad : Admite m i 1 := by
    intro u hu j _ eq
    obtain ⟨d,f⟩ := Nat.find_spec e
    apply Nat.find_min e hu
    exact ⟨d+j,by rw [Salidas.sumar,f,←Salidas.sumar];exact eq⟩
  obtain ⟨d,f⟩ := Nat.find_spec e
  have small : ∃ D≤1, Inicial D 1 ∧ iterar D 1=iterar i m := by
    rw [show iterar i m=iterar d 1 from f.symm]
    rcases Mayoria.alterna d with v|v
    · exact ⟨0,by omega,by intro k hk;omega,v.symm⟩
    · refine ⟨1,by omega,?_,v.symm⟩
      intro j hj
      rw [show j=0 by omega]
      decide
  obtain ⟨D,hd,ini,p⟩ := small
  apply lleno (H:=i) (J:=1)
  intro b hb
  have lo := (mem_Ico.mp hb).1
  have z := tope D 1
  exact alza (by decide) (by omega) p ini ad le_rfl hd (by omega)

theorem baja (hm : 3≤m) (h : Test m a) : Precio.Baja m := by
  obtain ⟨_,_,r,hr,l,_,_,_,_,e⟩ := retorno hm h
  exact ⟨r,hr,l,QuinceMenos.encuentro e.symm⟩

theorem ley (a : ℕ) : LeyDeOmar ↔ ∀ m, 3≤m → Test m a := by
  constructor
  · intro h m hm
    exact desde_uno hm (ley_implica_collatz h _ (by omega)) a
  · intro h m hm
    rcases Nat.eq_or_lt_of_le hm with e|e
    · subst m
      exact ⟨1,by decide,by decide,QuinceMenos.encuentro (i:=1) (j:=0) rfl⟩
    · exact baja e (h _ e)

theorem padres (a : ℕ) :
    Collatz ↔ ∀ m, MF≤m → m%MF ∈ QuinceMenos.pendientes → Test m a := by
  constructor
  · intro h m hm _
    have g : 3≤m := le_trans (by decide : 3≤MF) hm
    exact desde_uno g (h m (by omega)) a
  · intro z x hx
    obtain ⟨m,hm,e,_⟩ := Raices.existe hx
    have d : m=1 := by
      by_contra! g
      have p := hm.1
      obtain ⟨a,b⟩ := Raices.obligado hm (by omega)
      have k : 3≤m := le_trans (by decide : 3≤MF) a
      obtain ⟨r,hr,hi,he⟩ := baja k (z _ a b)
      exact hi.not_ge (hm.2 r hr he)
    exact (llega_a_1_iff x).mpr (by rwa [d] at e)

end LeyAfin
#print axioms LeyAfin.llenado
#print axioms LeyAfin.exacta
#print axioms LeyAfin.plena
#print axioms LeyAfin.ley
#print axioms LeyAfin.padres
