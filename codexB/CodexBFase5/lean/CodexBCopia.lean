import CodexBArbolCima

/- Codex B · Datos que bastan para reproducir las flechas de L dentro
   de una zona cerrada. El parámetro par conserva también la cima. -/
namespace CodexBCopia
open Salidas Reinicios CodexBPrimerExceso CodexBCertificadoLocal CodexBArbolCima
open CodexBTraslado CodexBFila
variable {b c H k x y u v : ℕ} {f : ℕ → ℕ}

structure Copia (b c : ℕ) (f : ℕ → ℕ) : Prop where
  raiz : f (b+1)=c+1
  envia : ∀ {x}, Zona b x → Zona c (f x)
  sobre : ∀ {v}, Zona c v → ∃ x, Zona b x ∧ f x=v
  orden : ∀ {x y}, Zona b x → Zona b y → (f x≤f y ↔ x≤y)
  dos : ∀ {x}, Zona b x → f x%2=x%2
  tres : ∀ {x}, Zona b x → f x%3=x%3
  paso : ∀ {x}, Zona b x → x≤b → f (T x)=T (f x)

theorem zona_raiz (b : ℕ) : Zona b (b+1) := Sale.fuera (by omega)

theorem Copia.igual (g : Copia b c f) (p : Zona b x) (q : Zona b y) :
    f x=f y ↔ x=y := by
  have := g.orden p q
  have := g.orden q p
  omega

theorem Copia.interior (g : Copia b c f) (p : Zona b x) : f x≤c ↔ x≤b := by
  have t := g.orden (zona_raiz b) p
  rw [g.raiz] at t
  omega

theorem Copia.admite (g : Copia b c f) (p : Zona b x) :
    Admite (f x) ↔ Admite x := by rw [Admite,g.dos p,g.tres p,Admite]

theorem sigue (p : Zona b x) (l : x≤b) : Zona b (T x) := by
  cases p with
  | fuera h => omega
  | dentro _ q => exact q

theorem existe_funcion (h : 0<H) (r : Corto b H) (k : ℕ) :
    ∃ f : ℕ → ℕ, ∀ x, Zona b x → Par (b+1) H k x (f x) := by
  classical
  have p (x : ℕ) : ∃ u, Zona b x → Par (b+1) H k x u := by
    by_cases v : Zona b x
    · obtain ⟨i,l,e⟩ := fecha h r v
      exact ⟨_,fun _=>⟨i,l.le,e.1,rfl⟩⟩
    exact ⟨0,fun q=>False.elim (v q)⟩
  exact ⟨fun x=>(p x).choose,fun x=>(p x).choose_spec⟩

theorem construye (a : 3^(H+H)<b+1) (h : 0<H) (r : Corto b H)
    (t : c=b+3^H*k) (d : 2∣k) (w : ∀ x, Zona b x → Par (b+1) H k x (f x)) :
    Copia b c f := by
  have u {x i : ℕ} (e : Zona b x) (l : i≤H) (g : iterar i x=b+1) :
      f x=x+CodexBTraslado.paso H i x*k :=
    (igual a (w _ e) ⟨i,l,g,rfl⟩).mpr rfl
  constructor
  · have p := (igual a (w _ (zona_raiz b)) (cima _ H k)).mpr rfl
    omega
  · intro x e
    obtain ⟨i,l,g⟩ := fecha h r e
    rw [u e l.le g.1]
    exact fin ((a_tiempo a l.le g.1 t).mpr g)
  · intro v e
    obtain ⟨x,g,l⟩ := completo a h r t e
    exact ⟨x,g,(igual a (w _ g) l).mpr rfl⟩
  · exact fun p q=>orden a (w _ p) (w _ q)
  · intro x e
    obtain ⟨i,l,g,w'⟩ := w x e
    obtain ⟨s,m⟩ := d
    rw [w',m,mul_comm 2,←mul_assoc,Nat.add_mul_mod_self_right]
  · intro x e
    obtain ⟨i,l,g⟩ := fecha h r e
    have p : 0<H-peso i x := by have := Cota.tope i x;omega
    obtain ⟨j,q⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [u e l.le g.1,CodexBTraslado.paso,q,pow_succ,←mul_assoc,
      mul_right_comm _ 3 k,Nat.add_mul_mod_self_right]
  intro x e m
  obtain ⟨i,l,g⟩ := fecha h r e
  cases i with
  | zero => have v : x=b+1 := g.1;omega
  | succ i =>
    rw [u e l.le g.1,avanza l.le]
    exact u (sigue e m) (by omega) (fin_mas g).1

theorem levanta (a : 3^(H+H)<b+1) (h : 0<H) (r : Corto b H)
    (t : c=b+3^H*k) (d : 2∣k) : ∃ f, Copia b c f ∧
      ∀ x i, Zona b x → i≤H → iterar i x=b+1 →
        f x=x+CodexBTraslado.paso H i x*k := by
  obtain ⟨f,w⟩ := existe_funcion h r k
  exact ⟨f,construye a h r t d w,fun x i e l g=>
    (igual a (w _ e) ⟨i,l,g,rfl⟩).mpr rfl⟩

end CodexBCopia
#print axioms CodexBCopia.construye
#print axioms CodexBCopia.levanta
