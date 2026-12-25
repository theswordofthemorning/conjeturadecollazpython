import CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres

/- Codex B · R2083 · Avocetas. Una casilla de cualquier precisión compatible con las dos guías admite testigos en todo resto adicional coprimo con seis. -/
namespace CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos paso clase divide)
open CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres (recorta)
variable {D L a m : ℕ}

theorem disponibles (D L z B : ℕ) (p : 0<m) (h : Nat.Coprime 6 m) :
    ∃n,B<n ∧ Dos D L n ∧ n≡z [MOD m] := by
  have h' : Nat.Coprime (2*3) m := h
  obtain ⟨dos,tres⟩ := Nat.coprime_mul_iff_left.mp h'
  let s := paso D L
  have ps : 0<s := by unfold s paso; positivity
  have cop : Nat.Coprime s m :=
    Nat.coprime_mul_iff_left.mpr ⟨dos.pow_left D,tres.pow_left (inferior L)⟩
  obtain ⟨r,l,j⟩ := clase D L
  obtain ⟨b,f,g⟩ := Nat.chineseRemainder cop r z
  have e : b%s=r := Eq.trans f (Nat.mod_eq_of_lt l)
  have v := Nat.mod_add_div b s
  rw [e] at v
  refine ⟨b+s*(m*(B+1)),?_,(j _).mpr ⟨b/s+m*(B+1),?_⟩,?_⟩
  · have := Nat.le_mul_of_pos_left (B+1) (Nat.mul_pos ps p)
    rw [mul_assoc] at this
    omega
  · change b+s*(m*(B+1))=r+s*(b/s+m*(B+1))
    rw [mul_add s (b/s),←add_assoc,v]
  · rw [mul_left_comm s m]
    exact (show b+m*(s*(B+1))≡b [MOD m] by simp [Nat.ModEq]).trans g

theorem refina (ha : Dos D L a) (d l z B : ℕ) (p : 0<m) (h : Nat.Coprime 6 m) :
    ∃n,B<n ∧ Dos d l n ∧ n≡z [MOD m] ∧ ∃j,n=a+paso D L*j := by
  obtain ⟨n,t,u,w⟩ := disponibles (max d D) (max l L) z (max a B) p h
  have v : Dos D L n := recorta u (le_max_right ..) (le_max_right ..)
  have g : a≤n := (le_max_left ..).trans t.le
  obtain ⟨j,e⟩ := divide ha v g
  exact ⟨n,(le_max_right ..).trans_lt t,recorta u (le_max_left ..) (le_max_left ..),
    w,j,by rw [←e,Nat.add_sub_of_le g]⟩

end CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres
#print axioms CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres.disponibles
#print axioms CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres.refina
