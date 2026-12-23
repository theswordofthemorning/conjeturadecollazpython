import CodexBPararOCambiar

/- Codex B · A toda precisión fija existen dos subfamilias del mismo
   padre indistinguibles por esos residuos, con respuestas opuestas.
   Se distinguen el mínimo de la ventana y el de la unión completa. -/
namespace CodexBDosSubfamilias17
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBRedesEn31483 CodexBPasoEn31483 CodexBSegmento31483
open CodexBEleccionDeRuta CodexBPararOCambiar
variable {n m q k a b : ℕ}

def quieto (n : ℕ) :=
  (∀ y, CodexBRedDeOmar.Misma (A n) y → y=A n) ∧
  (∀ y, CodexBEncuentroDieciseis.misma (A n) y → y=A n)

def contrarios (q k n m : ℕ) :=
  n ≡ m [MOD q] ∧ quieto n ∧ quieto m ∧ seDetiene k n ∧ cambiaPadre k m ∧
  primera (A n) ∧ minimo 17 (A n) ∧ ¬primera (A m) ∧ ¬minimo 17 (A m) ∧
  ∃ v, grupo 17 (A m) (B v) ∧ 2^(k+1)*B v<A m

theorem quietud (a : n ≡ 0 [MOD 177147]) : quieto n :=
  ⟨fun _=>aislado (.inl a),fun _=>aislado_16 (.inl a)⟩

theorem compara (u : n ≡ m [MOD q]) (p : seDetiene k n) (f : cambiaPadre k m)
    (s : n ≡ 0 [MOD 177147]) (t : m ≡ 0 [MOD 177147]) : contrarios q k n m := by
  obtain ⟨r,g,l⟩ := p
  have h := minimo_al_parar g s l
  have d := factor f
  have z : ¬minimo 17 (A m) := by
    intro w
    obtain ⟨v,j,e⟩ := d
    have b := w _ j
    have c : 1≤2^(k+1) := by change 0<2^(k+1);positivity
    have := Nat.mul_le_mul_right (B v) c
    omega
  exact ⟨u,quietud s,quietud t,⟨r,g,l⟩,f,h,menor h,fun w=>z (menor w),z,d⟩

theorem compara_serie (l : a≤17*k) (v : Odd b) (p : seDetiene k n)
    (f : cambiaPadre k m) (s : n ≡ 0 [MOD 177147*b]) (t : m ≡ 0 [MOD 177147*b]) :
    contrarios (2^a*b) k n m := by
  refine compara ?_ p f (s.of_dvd (dvd_mul_right _ _)) (t.of_dvd (dvd_mul_right _ _))
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr v).pow_left a)).mp
  refine ⟨?_,(s.trans t.symm).of_dvd (dvd_mul_left _ _)⟩
  obtain ⟨_,g,_⟩ := p
  obtain ⟨_,h,_⟩ := f
  exact (mismos_bits g h).of_dvd (pow_dvd_pow _ l)

theorem dos_series (d : 0<q) (L : ℕ) :
    ∃ k≥L, ∃ r b s h : ℕ, 0<b ∧ 0<h ∧ ∀ i j, contrarios q k (r+b*i) (s+h*j) := by
  obtain ⟨a,m,g,e⟩ := Nat.exists_eq_two_pow_mul_odd d.ne'
  have v : Odd (177147*m) := (by decide : Odd 177147).mul g
  obtain ⟨r,b,u,f⟩ := cada (parada (a+L)) v
  obtain ⟨s,h,w,t⟩ := cada (cambio (a+L)) v
  rw [e]
  exact ⟨a+L,by omega,r,b,s,h,u,w,fun i j=>
    compara_serie (by omega) g (f i).1 (t j).1 (f i).2 (t j).2⟩

theorem padre (n : ℕ) : A n=CodexBArranque.P 31483 (2*n) := by
  rw [A,CodexBArranque.P]
  omega

theorem indices (u : contrarios q k n m) : 2*n ≡ 2*m [MOD q] ∧ A n ≡ A m [MOD q] :=
  ⟨u.1.mul_left 2,(u.1.mul_left 1179648).add_left _⟩

end CodexBDosSubfamilias17
#print axioms CodexBDosSubfamilias17.dos_series
#print axioms CodexBDosSubfamilias17.indices
