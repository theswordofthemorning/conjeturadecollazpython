import CodexBPrimeroPrecio

/- Codex B · Relación entre el primer pendiente, el primer origen
   que alcanza el nivel, el compañero del ganador y el ganador. -/
namespace CodexBEscalasPrecio
open Salidas CodexBCabezaRecord CodexBPrimeroPrecio CodexBParejaPrecio
open CodexBPermanentePrecio CodexBParejaFranja CodexBEntrada
open CodexBMinimoFranja CodexBMenorContraejemplo CodexBPrimerExceso
open IgualdadIdentitaria
variable {x m v k N B : ℕ}

theorem orden (h : 2≤k) : M k≤minimo k ∧ minimo k≤F (2^k) ∧ F (2^k)≤V (2^k) := by
  have l : 3≤2^k := h.trans_lt Nat.lt_two_pow_self
  have p := aceptado l
  have t := (lectura p).2.1
  obtain ⟨i,e,_⟩ := hasta t.2.2.1
  exact ⟨frontera h,CodexBMinimoFranja.cota ⟨t.1,i,by rw [F,e];exact (alto p).le⟩,
    (companero _).2⟩

theorem menor (p : 0<x) (r : ¬Repite x) : ∃ v, CodexBPrimeroPrecio.Menor v := by
  classical
  obtain ⟨y,_,u⟩ := CodexBCentroFuga.minimo p r
  have h : ∃ v, Permanente v := ⟨_,u⟩
  exact ⟨_,Nat.find_spec h,fun _ t=>Nat.find_min' h t⟩

theorem fija : (∃ x, 0<x ∧ ¬Repite x) ↔
    ∃ m v K, ∀ N≥K, V N=v ∧ F N=m := by
  constructor
  · rintro ⟨x,p,h⟩
    obtain ⟨v,r⟩ := menor p h
    obtain ⟨m,u,t,_⟩ := Raices.existe r.1.1
    exact ⟨m,v,(pareja _ _).mpr ⟨r,u,r.1,identicos_symm t⟩⟩
  rintro ⟨m,v,h⟩
  have u := ((pareja m v).mp h).1.1
  exact ⟨v,u.1,fuga.mpr (escapa u)⟩

theorem sin_fuga :
    (∀ x, 0<x → Repite x) ↔ ∀ B, ∃ K, ∀ N≥K, B<V N := by
  constructor
  · exact fun h _=>CodexBPrimeroPrecio.sube
      (fun x p _ g=>fuga.mpr (escapa g) (h _ p))
  intro h x p
  by_contra r
  obtain ⟨v,_,a⟩ := CodexBCentroFuga.minimo p r
  obtain ⟨K,t⟩ := h v
  exact (t K le_rfl).not_ge (CodexBPrimeroPrecio.techo a K)

theorem acotado :
    (∃ x, 0<x ∧ ¬Repite x) ↔ ∃ B, ∀ N, V N≤B := by
  constructor
  · rintro ⟨x,p,h⟩
    obtain ⟨y,_,t⟩ := CodexBCentroFuga.minimo p h
    exact ⟨y,CodexBPrimeroPrecio.techo t⟩
  rintro ⟨B,g⟩
  by_contra! r
  obtain ⟨K,t⟩ := sin_fuga.mp r B
  exact (t K le_rfl).not_ge (g K)

theorem diagnostico (u : CodexBMenorContraejemplo.Menor m)
    (a : ∀ x, 0<x → Repite x) (B : ℕ) :
    ∃ K, ∀ k≥K, M k=m ∧ B<V (2^k) := by
  obtain ⟨A,t⟩ := (CodexBMenorContraejemplo.fija _).mpr u
  obtain ⟨D,h⟩ := sin_fuga.mp a B
  exact ⟨A+D,fun k l=>⟨t _ (by omega),h _ ((by omega : D≤k).trans Nat.lt_two_pow_self.le)⟩⟩

end CodexBEscalasPrecio

#print axioms CodexBEscalasPrecio.orden
#print axioms CodexBEscalasPrecio.fija
#print axioms CodexBEscalasPrecio.sin_fuga
#print axioms CodexBEscalasPrecio.acotado
#print axioms CodexBEscalasPrecio.diagnostico

