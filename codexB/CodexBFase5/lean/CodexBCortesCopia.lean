import CodexBCopia

/- Codex B · Una comparación por orden dentro de la misma zona decide
   el líder a cada corte inferior. Las retiradas interiores se copian. -/
namespace CodexBCopia
open Salidas CodexBPrimerExceso CodexBArbolCima
variable {b c x y z u v h j : ℕ} {f : ℕ → ℕ}

structure Cortes (b c h j : ℕ) (f : ℕ → ℕ) : Prop where
  izq : h≤b
  der : j≤c
  mismo : ∀ {x}, Zona b x → (f x≤j ↔ x≤h)

theorem Copia.cortes (g : Copia b c f) : Cortes b c b c f :=
  ⟨le_rfl,le_rfl,fun p=>g.interior p⟩

theorem Cortes.sale (a : Cortes b c h j f) (g : Copia b c f) (p : Zona b x)
    (s : Sale h x y) : Zona b y ∧ Sale j (f x) (f y) := by
  induction s with
  | fuera m =>
    exact ⟨p,Sale.fuera (lt_of_not_ge (fun l=>m.not_ge ((a.mismo p).mp l)))⟩
  | @dentro x y m _ ih =>
    have d := m.trans a.izq
    obtain ⟨u,r⟩ := ih (sigue p d)
    rw [g.paso p d] at r
    exact ⟨u,Sale.dentro ((a.mismo p).mpr m) r⟩

theorem Cortes.lider (a : Cortes b c h j f) (g : Copia b c f) (p : Zona b x)
    (s : Lider h y x) : Lider j (f y) (f x) := by
  obtain ⟨r,u⟩ := a.sale g p s.2.2.1
  refine ⟨pos (g.envia p),(a.mismo p).mpr s.2.1,u,?_⟩
  intro v _ l w
  have e : Zona c v := prolonga w a.der (g.envia r)
  obtain ⟨z,q,rfl⟩ := g.sobre e
  have m : z<x := lt_of_not_ge (fun t=>l.not_ge ((g.orden p q).mpr t))
  obtain ⟨y',d⟩ := corta q a.izq
  obtain ⟨k,t⟩ := a.sale g q d
  have z1 := (g.igual k r).mp (unico t w)
  subst y'
  exact s.2.2.2 z (pos q) m d

theorem Cortes.activo (a : Cortes b c h j f) (g : Copia b c f) (p : Zona b x) :
    Activo j (f x) ↔ Activo h x := by
  constructor
  · rintro ⟨v,w⟩
    obtain ⟨y,r⟩ := corta p a.izq
    obtain ⟨_,e⟩ := a.sale g p r
    have eq := unico w.2.2.1 e
    subst v
    refine ⟨y,pos p,(a.mismo p).mp w.2.1,r,?_⟩
    intro z _ l t
    have q : Zona b z := prolonga t a.izq (despues r a.izq p)
    have d : f z<f x := lt_of_not_ge (fun u=>l.not_ge ((g.orden p q).mp u))
    exact w.2.2.2 (f z) (pos (g.envia q)) d (a.sale g q t).2
  rintro ⟨y,e⟩
  exact ⟨_,a.lider g p e⟩

theorem Copia.retiro_interior (g : Copia b c f) (p : Zona b x)
    (r : Zona b (h+1)) (l : h+1≤b) (e : f (h+1)=j+1)
    (u : SaleDeLista h x) : SaleDeLista j (f x) := by
  have m := (g.interior r).mpr l
  have a : Cortes b c h j f := by
    refine ⟨by omega,by omega,fun q=>?_⟩
    have := g.orden r q
    omega
  have d : Cortes b c (h+1) (j+1) f :=
    ⟨l,by omega,fun q=>by rw [←e];exact g.orden q r⟩
  exact ⟨(a.activo g p).mpr u.1,fun z=>u.2 ((d.activo g p).mp z)⟩

end CodexBCopia
#print axioms CodexBCopia.Cortes.sale
#print axioms CodexBCopia.Cortes.lider
#print axioms CodexBCopia.Cortes.activo
#print axioms CodexBCopia.Copia.retiro_interior
