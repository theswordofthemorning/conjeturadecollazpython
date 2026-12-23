import CodexBCambioDeOrden

/- Codex B · Dadas las verificaciones por debajo de m, cualquier
   carta en el alcance de la brecha se realiza en la clase de 1.
   Si el propio origen no la alcanza, las copias se pueden tomar tan
   altas como se quiera y en la misma progresión. -/
namespace CodexBCartaEnUno
open Salidas (iterar)
open IgualdadIdentitaria
open Hienas
open CodexBIdentidad (shortcut)
open CodexBCartaEntera (Datos carta)
open CodexBOrdenPorSuelo (Respeta impide)
open CodexBOrdenDelMapa (limite)
open CodexBCosteDelUno (Suelo)
open CodexBBrechaDelMapa (Brecha)
open CodexBCambioDeOrden (traslada)
attribute [local irreducible] Salidas.T iterar Reinicios.peso
variable {D M x y z m v : ℕ}

def Tramo (m : ℕ) := ∀ y, 0<y → y<m → Identicos y 1

theorem lab : Tramo 589824 :=
  fun y p g=>(llega_a_1_iff _).mp (BasesPadres.intervalo y p g)

theorem suelo (f : Tramo m) (p : 0<x) (a : ¬Identicos x 1) : Suelo m x := by
  intro y i j e
  by_contra! h
  exact a (identicos_trans ((shortcut _ _).mpr ⟨i,j,e.symm⟩)
    (f y (CodexBSeisElevado.positiva p e) h))

theorem todas (h : Respeta D x) (u : 0<M) (g : 0<v) (e : 0<z) (B L : ℕ) :
    let P := 6^D*M*v
    ∃ t>B, ∃ d w, ∀ i≤L,
      let y := x%P+P*(t+i)
      x<y ∧ B<y ∧ x ≡ y [MOD P] ∧ carta D M x=carta D M y ∧
      iterar d y = iterar d z ∧ Reinicios.peso d y=w ∧ Identicos y z := by
  let P := 6^D*M*v
  have a : 0<P := by unfold P;positivity
  obtain ⟨W,f⟩ := CodexBFilasDescenso.fase e a L (x+B) 0
  obtain ⟨d,H⟩ := f W le_rfl
  obtain ⟨t,q,_,j⟩ := H d le_rfl
  refine ⟨t,by omega,d,W,fun i l=>?_⟩
  let y := x%P+P*(t+i)
  have b : x+B<y := by
    have := Nat.le_mul_of_pos_left (t+i) a
    unfold y;omega
  have r : x ≡ y [MOD P] := by
    unfold y Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have c := j i l (x%P) (Nat.mod_lt _ a)
  refine ⟨show x<y by omega,show B<y by omega,r,?_,c.1,c.2,
    (shortcut _ _).mpr ⟨d,d,c.1⟩⟩
  obtain ⟨n,k⟩ := (Nat.modEq_iff_dvd' (by omega : x≤y)).mp r
  change carta D M x = carta D M y
  unfold P at k
  rw [mul_assoc,mul_assoc] at k
  rw [show y=x+6^D*(M*(v*n)) by omega]
  exact (traslada h _ _).symm

theorem copia (f : Tramo m) (l : 0<m) (b : Brecha m D)
    (u : 0<M) (p : 0<x) (a : ¬Identicos x 1) (e : 0<z) (B : ℕ) :
    ∃ y, B<y ∧ x<y ∧ x ≡ y [MOD 6^D*M] ∧ carta D M x=carta D M y ∧ Identicos y z := by
  have h := impide (suelo f p a) l b
  obtain ⟨_,_,_,_,r⟩ := todas h u (by decide : 0<1) e B 0
  obtain ⟨q,t,v,j,_,_,s⟩ := r 0 le_rfl
  exact ⟨_,t,q,v.of_dvd (dvd_mul_right _ _),j,s⟩

theorem testigo (f : Tramo m) (l : 0<m) (b : Brecha m D) (u : 0<M) (p : 0<x) :
    ∃ y, 0<y ∧ carta D M x=carta D M y ∧ Identicos y 1 := by
  by_cases a : Identicos x 1
  · exact ⟨x,p,rfl,a⟩
  obtain ⟨y,r,_,_,c,g⟩ := copia f l b u p a (by decide : 0<1) 0
  exact ⟨y,r,c,g⟩

theorem regla (f : Tramo m) (l : 0<m) (b : Brecha m D) (u : 0<M)
    (A : Datos → Prop) (p : 0<x) (q : A (carta D M x)) :
    ∃ y, 0<y ∧ A (carta D M y) ∧ Identicos y 1 := by
  obtain ⟨y,r,h,t⟩ := testigo f l b u p
  exact ⟨y,r,h ▸ q,t⟩

theorem corta (q : D≤565) (u : 0<M) (p : 0<x) :
    ∃ y, 0<y ∧ carta D M x=carta D M y ∧ Identicos y 1 :=
  testigo lab (by decide) (CodexBDosUmbrales.laboratorio q) u p

theorem larga (f : Tramo (2^71)) (q : D≤57104163801) (u : 0<M) (p : 0<x) :
    ∃ y, 0<y ∧ carta D M x=carta D M y ∧ Identicos y 1 :=
  testigo f (by decide) (CodexBDosUmbrales.grande q) u p

end CodexBCartaEnUno
#print axioms CodexBCartaEnUno.lab
#print axioms CodexBCartaEnUno.suelo
#print axioms CodexBCartaEnUno.todas
#print axioms CodexBCartaEnUno.copia
#print axioms CodexBCartaEnUno.testigo
#print axioms CodexBCartaEnUno.regla
#print axioms CodexBCartaEnUno.corta
#print axioms CodexBCartaEnUno.larga
