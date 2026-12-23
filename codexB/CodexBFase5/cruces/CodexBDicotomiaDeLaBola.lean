import CodexBCopiaLaBola

/- Codex B · Dicotomía exacta. A cada radio, o bien la misma
   vista tiene un número finito de centros, o aparece en bloques
   tan grandes como se quiera en cada clase prefijada. -/
namespace CodexBDicotomiaDeLaBola
open CodexBEncuentroDieciseis (viajero)
open CodexBRedEnUno (Igual Reconoce radio viajeros)
open CodexBOrdenDeLaBola (Compatible finita)
open CodexBCopiaLaBola (periodo traslada)
open CodexBTrasladaLaBola (borde)
open CodexBOrdenDelMapa (limite)
open Salidas (iterar)
open Reinicios (peso)
open IgualdadIdentitaria Hienas
open CodexBIdentidad (shortcut)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes periodo
variable {x y z v R : ℕ}
set_option maxHeartbeats 1650000

theorem congruente (h : viajero x) (p : Compatible R x)
    (q : x ≡ y [MOD periodo R]) (l : x+periodo R*borde R x<y) :
    Igual R x y := by
  obtain ⟨n,k⟩ := (Nat.modEq_iff_dvd' (by omega : x≤y)).mp q
  have t : borde R x<n := Nat.lt_of_mul_lt_mul_left (by omega :
    periodo R*borde R x<periodo R*n)
  rw [show y=x+periodo R*n by omega]
  exact traslada h p t

theorem bloques (h : viajero x) (p : Compatible R x) (g : 0<v)
    (e : 0<z) (B L : ℕ) :
    let M := periodo R*v
    ∃ t>B, ∃ k w, ∀ i≤L,
      let y := x%M+M*(t+i)
      x<y ∧ B<y ∧ x ≡ y [MOD M] ∧ viajero y ∧ Igual R x y ∧
      iterar k y = iterar k z ∧ peso k y=w ∧ Identicos y z := by
  let M := periodo R*v
  have a : 0<M := by unfold M periodo;positivity
  let C := x+periodo R*borde R x
  obtain ⟨W,f⟩ := CodexBFilasDescenso.fase e a L (C+B) 0
  obtain ⟨k,H⟩ := f W le_rfl
  obtain ⟨t,q,_,j⟩ := H k le_rfl
  refine ⟨t,by omega,k,W,fun i l=>?_⟩
  let y := x%M+M*(t+i)
  have b : C+B<y := by
    have := Nat.le_mul_of_pos_left (t+i) a
    unfold y;omega
  have r : x ≡ y [MOD M] := by
    unfold y Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have c := j i l (x%M) (Nat.mod_lt _ a)
  have S := congruente h p (r.of_dvd (dvd_mul_right _ _)) (by unfold C at b;omega)
  exact ⟨show x<y by unfold C at b;omega,show B<y by omega,r,viajeros S h,S,c.1,c.2,
    (shortcut _ _).mpr ⟨k,k,c.1⟩⟩

theorem copia (h : viajero x) (p : Compatible R x) (e : 0<z) (B : ℕ) :
    ∃ y, B<y ∧ x<y ∧ viajero y ∧ Igual R x y ∧ Identicos y z := by
  obtain ⟨_,_,_,_,f⟩ := bloques h p (by decide : 0<1) e B 0
  obtain ⟨l,g,_,a,b,_,_,c⟩ := f 0 le_rfl
  exact ⟨_,g,l,a,b,c⟩

theorem exacta (h : viajero x) : Compatible R x ↔
    ∃ y, limite (radio R)≤y ∧ Igual R x y := by
  constructor
  · intro p
    obtain ⟨y,l,_,_,e,_⟩ := copia h p (by decide : 0<1) (limite (radio R))
    exact ⟨y,l.le,e⟩
  rintro ⟨y,l,e⟩
  exact of_not_not (fun p=>l.not_gt (finita p e))

theorem todas (h : viajero x) : Compatible R x ↔
    ∀ z, 0<z → ∀ B, ∃ y, B<y ∧ viajero y ∧ Igual R x y ∧ Identicos y z := by
  constructor
  · intro p z e B
    obtain ⟨y,l,_,a,b,c⟩ := copia h p e B
    exact ⟨y,l,a,b,c⟩
  intro g
  obtain ⟨y,l,_,b,_⟩ := g 1 (by decide) (limite (radio R))
  exact (exacta h).mpr ⟨y,l.le,b⟩

theorem necesario (h : viajero x) (g : Reconoce R x) : ¬Compatible R x := by
  intro p
  obtain ⟨y,l,_,a,b,_⟩ := copia h p (by decide : 0<1) x
  exact l.ne (g y a b).symm

theorem destino (h : viajero x) (p : Compatible R x)
    (g : ∀ y, viajero y → Igual R x y → (Identicos x 1 ↔ Identicos y 1)) : Collatz := by
  obtain ⟨a,_,_,t,f,b⟩ := copia h p (by decide : 0<1) 0
  intro z e
  obtain ⟨y,_,_,u,k,c⟩ := copia h p e 0
  exact (llega_a_1_iff _).mpr
    (identicos_trans (identicos_symm c) ((g y u k).mp ((g a t f).mpr b)))

end CodexBDicotomiaDeLaBola
#print axioms CodexBDicotomiaDeLaBola.bloques
#print axioms CodexBDicotomiaDeLaBola.exacta
#print axioms CodexBDicotomiaDeLaBola.todas
#print axioms CodexBDicotomiaDeLaBola.necesario
#print axioms CodexBDicotomiaDeLaBola.destino
