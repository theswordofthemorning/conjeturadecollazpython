import CodexBVentanaPorPadre

/- Codex B · La condición de ser el menor de una componente
   admite una ventana diferente según el padre de partida. -/
namespace CodexBDescartaPorPadre
open CodexBTextoDeUves CodexBRutaAbierta CodexBSufijoDeCinco
open CodexBPrevioDeV CodexBBifurcacionInversa CodexBDosExcepciones
open CodexBLecturaUnica Pieza CodexBNudoCorto CodexBRedDeOmar
open CodexBVentanaPorPadre CodexBRegresaPorUves
variable {x y z a b n m i j r s t u : ℕ}

theorem cruce (h : Ruta x a n) (p : Nudo r s a z) (f : entera (dos r s))
    (g : Ruta y b m) (q : Cita t u 14 b z) : Compara x y := by
  have i : u=s := q.2.1.2.symm.trans p.2.1.2
  subst u
  have l : Ruta a z 2 := CodexBRutaAbierta.una (d:=dos r s) p
  have k : Ruta b z 1 := CodexBRutaAbierta.una (d:=Pieza.una t s) q
  rcases CodexBRutaAbierta.ultima g with e|⟨d,w,v,_,c,o,_⟩
  · obtain ⟨rfl,_⟩ := e
    obtain ⟨d1,d2⟩ := CodexBOrdenDeEntradas.orden p q
    exact ⟨fun h1=>(h1.not_ge ((sube h).1.trans d1.le)).elim,
      fun _=>breve k l d1 d2 le_rfl⟩
  obtain ⟨j,nx⟩ := separa p f q c
  obtain ⟨rfl,_⟩ := vacia h nx
  have m0 := CodexBPrevioDeV.segunda p f q ⟨d,w,c⟩
  cases d with
  | una _ _ => rw [paso] at j;omega
  | dos t u =>
    have a0 := CodexBCincoUnidades.doble p.1 m0 c
    have e := CodexBCortesDeRama.trece p.1 m0 c
    have r0 : Ruta w z 3 := une (CodexBRutaAbierta.una c) k
    constructor
    · intro b0
      by_cases d0 : 5≤v
      · obtain ⟨_,_,_,_,d1,d2,d3,_⟩ := sufijo o d0
        exact opuesta l (une d1 r0) (suficiencia d1 d2 a0) (by omega) e
      exact opuesta l (une o r0) b0 (by omega) e
    intro b0
    exact breve (une o r0) l b0 (CodexBPrimeraGanancia.tiempo p.1 m0 c o b0) le_rfl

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

theorem criterio : ¬Minima x ↔ Ventana x := by
  constructor
  · intro t
    obtain ⟨y,z,i,j,h,_,p,q⟩ := not_not.mp (mt CodexBNoventaYOcho.minimo.mpr t)
    exact (recorta p q).1 h
  rintro ⟨y,z,L,K,h,p,q,_⟩ g
  exact h.not_ge (g y ⟨z,_,_,abre p,abre q⟩)

theorem inmediato (h : CodexBCortesPorPadre.unidades (x%589824)=0) :
    Minima x ↔ ¬previo x := by
  constructor
  · rintro f ⟨d,w,p⟩
    exact (orden p).not_ge (f w ⟨x,0,_,quieta _,CodexBRutaAbierta.una p⟩)
  intro g
  by_contra! e
  obtain ⟨y,z,L,K,l,p,q,i,_⟩ := criterio.mp e
  have f : x=z := sin_tiempo (show Ruta x z 0 by
    have a := abre p
    rwa [show CodexBTextoDeUves.largo L=0 by omega] at a)
  subst z
  exact l.ne (vacia (abre q) g).1

end CodexBDescartaPorPadre
#print axioms CodexBDescartaPorPadre.cruce
#print axioms CodexBDescartaPorPadre.recorta
#print axioms CodexBDescartaPorPadre.criterio
#print axioms CodexBDescartaPorPadre.inmediato
