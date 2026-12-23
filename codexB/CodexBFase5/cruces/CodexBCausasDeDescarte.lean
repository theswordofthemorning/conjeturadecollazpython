import CodexBCuatroDescartes

/- Codex B · Toda comparación en la red se reduce a una entrada,
   a la competencia directa de 14 con 28 o a uno de los dos lados
   del recorrido por el padre 33279. -/
namespace CodexBCausasDeDescarte
open CodexBTextoDeUves CodexBRutaAbierta CodexBSufijoDeCinco
open CodexBPrevioDeV CodexBBifurcacionInversa CodexBDosExcepciones
open CodexBLecturaUnica Pieza CodexBNudoCorto CodexBRedDeOmar
open CodexBCuatroDescartes CodexBRegresaPorUves
variable {x y z a b w n m i j r s t u : ℕ}

theorem simetria (p : Compara x y) : Compara y x := ⟨p.2,p.1⟩

theorem directo (p : Ruta x y n) : Compara x y := by
  refine ⟨fun l=>(l.not_ge (sube p).1).elim,fun l=>?_⟩
  rcases CodexBRutaAbierta.ultima p with e|⟨d,z,m,_,a,_⟩
  · omega
  exact .inl ⟨d,z,a⟩

theorem extendido (p : Nudo r s a z) (f : entera (dos r s)) (q : Cita 33279 s 14 b z)
    (o : Ruta y w n) (c : Nudo t 33279 w b) : Compara a y := by
  have e := cero q
  have h := CodexBPrevioDeV.segunda p f q ⟨.dos t 33279,w,c⟩
  have g := CodexBCincoUnidades.doble p.1 h c
  by_cases l : 5≤n
  · obtain ⟨_,_,_,_,⟨L,_,d,m⟩,i,j,_⟩ := sufijo o l
    refine ⟨fun _=>.inr (.inr (.inr ⟨z,w,b,r,t,s,p,c,q,.inr ⟨_,L,m,by omega,?_⟩⟩)),
      fun y0=>(y0.not_ge (suficiencia o l g).le).elim⟩
    intro v;have := v.1;omega
  obtain ⟨L,_,rfl,m⟩ := o
  constructor
  · intro i
    have a0 := (CodexBMargenDeOnce.otro m (by omega) c q p e).mp i
    refine .inr (.inr (.inr ⟨z,w,b,r,t,s,p,c,q,?_⟩))
    exact or_iff_not_imp_left.mpr fun u=>
      ⟨y,L,m,by omega,fun d=>a0 ⟨not_not.mp u,d⟩⟩
  intro i
  obtain ⟨u,j,v⟩ := (CodexBMargenDeOnce.compara m (by omega) c q p e).mp i
  exact .inr (.inr (.inl ⟨w,L,m,j,v,t,b,s,z,⟨r,u⟩,c,q⟩))

theorem cruce (h : Ruta x a n) (p : Nudo r s a z) (f : entera (dos r s))
    (g : Ruta y b m) (q : Cita t u 14 b z) : Compara x y := by
  have i : u=s := q.2.1.2.symm.trans p.2.1.2
  subst u
  rcases CodexBRutaAbierta.ultima g with ⟨rfl,_⟩|⟨d,w,v,_,c,o,_⟩
  · have b0 := (sube h).1.trans (CodexBOrdenDeEntradas.orden p q).1.le
    exact ⟨fun l=>(l.not_ge b0).elim,fun _=>.inr (.inl ⟨a,z,r,t,s,p,q⟩)⟩
  obtain ⟨j,hd,ht,_,nx,_⟩ := CodexBPasoPor33279.clasifica p f q c
  subst d t
  obtain ⟨rfl,_⟩ := vacia h nx
  exact extendido p f q o c

theorem recorta (p : Ruta x z n) (q : Ruta y z m) : Compara x y := by
  induction n using Nat.strong_induction_on generalizing z m with
  | h n ih =>
    rcases CodexBRutaAbierta.ultima p with ⟨rfl,_⟩|⟨d,u,i,a,f,h,_⟩
    · exact simetria (directo q)
    rcases CodexBRutaAbierta.ultima q with ⟨rfl,_⟩|⟨e,v,j,b,g,l,_⟩
    · exact directo p
    have t : i<n := by have := ancho d;omega
    cases d with
    | una r s =>
      cases e with
      | una w m =>
        have eq := (corta f g).2.2
        subst v
        exact ih _ t h l
      | dos w m => exact simetria (cruce l g b h f)
    | dos r s =>
      cases e with
      | una w m => exact cruce h f a l g
      | dos w m =>
        have eq := (CodexBNudoCorto.atras f g).2
        subst v
        exact ih _ t h l

theorem exacto : ¬Minima x ↔ Cae x := by
  refine ⟨fun t=>?_,aplica⟩
  obtain ⟨y,z,i,j,h,_,p,q⟩ := not_not.mp (mt CodexBNoventaYOcho.minimo.mpr t)
  exact (recorta p q).1 h

theorem normal (p : ¬CodexBCortesPorPadre.opuesto (x%589824)) :
    ¬Minima x ↔ previo x ∨ Comparte x ∨ Camino x := by
  rw [exacto,Cae,or_iff_left (show ¬Opuesta x from fun e=>p (contrario e))]

end CodexBCausasDeDescarte
#print axioms CodexBCausasDeDescarte.extendido
#print axioms CodexBCausasDeDescarte.recorta
#print axioms CodexBCausasDeDescarte.exacto
#print axioms CodexBCausasDeDescarte.normal
