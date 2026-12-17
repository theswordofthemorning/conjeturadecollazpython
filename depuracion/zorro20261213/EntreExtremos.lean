/- Los dos extremos de una huella dan un intervalo de accesibilidad.
   Una laguna entre ellos produciría un ciclo no trivial. -/
import ExtremoMonotono
namespace EntreExtremos
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal VisitaFuente
open TrasladoBajadas RetornoFuente IntervaloVisitas SelectorFinal
variable {x y s t n i j d r H : Nat}

theorem encuentro (q : Alcanza x t) (w : Terminal t) : Junta x t := by
  obtain ⟨i,u⟩ := q
  exact HuellaPrefijo.misma (contiene (H:=i) ⟨i,Nat.le_refl _,u,w⟩)

theorem ciclica (q : Alcanza x s) (o : Fuente n s) (w : Periodico (Z n)) :
    Ciclica x := by
  have c := suficiente o ((periodo o).mpr w)
  have j := encuentro q o.2
  refine ⟨?_,fun h => c.2 ((mismo_fin j).mp h)⟩
  obtain ⟨a,b,u⟩ := j
  obtain ⟨i,k,h,e⟩ := c.1
  refine ⟨a+i,a+k,by omega,?_⟩
  rw [sumar,sumar,u,← sumar,← sumar,Nat.add_comm b i,Nat.add_comm b k,sumar,sumar,e]

theorem principio (g : 0<x) (p : Hasta x s d r) (w : Terminal t) :
    Alcanza x t ↔ Alcanza s t := by
  have a : Alcanza x s := ⟨0,(final p).1⟩
  refine ⟨?_,trans g a⟩
  intro q
  by_cases h : t=1
  · subst t
    have u : Llega x := (mismo_fin (encuentro q w)).mpr ⟨0,rfl⟩
    obtain ⟨i,v⟩ := (mismo_fin (encuentro a (final p).2)).mp u
    exact ⟨i,by rw [v]; exact mismo _⟩
  have u : 0<t := by
    obtain ⟨i,l⟩ := q
    exact (cota (positivo g i) (Classical.choose_spec l)).1
  obtain ⟨m,f⟩ := corresponde u w h
  obtain ⟨i,l⟩ := (preciso f).mp q
  have e : s≠1 := fun v => (ausencia g p).mp v ⟨i,m,l⟩
  have us := (cota g (Classical.choose_spec (final p).1)).1
  obtain ⟨n,b⟩ := corresponde us (final p).2 e
  obtain ⟨j,c⟩ := (identifica g p).mpr b
  have y : iterar (j+2) x=Z n := by rw [sumar j 2]; exact dos.mp c.1
  have z : j≤i := by
    rw [sumar i 2] at l
    exact Nat.le_of_not_gt fun v => c.2 _ v m (dos.mpr l)
  rcases Nat.eq_or_lt_of_le z with rfl|v
  · have eq : n=m := by unfold Z at l y; omega
    subst m
    exact igual (FuenteTerminal.unica b f)
  have u : Acceso (18*n+13) t := by
    apply (orden f).mpr
    refine ⟨i-(j+1),?_⟩
    rw [← y,← sumar,show j+2+(i-(j+1)+1)=i+2 by omega,l]
  obtain ⟨k,_,l⟩ := TrasladoBajadas.fecha b
  have b1 : Alcanza s (18*n+13) := ⟨k+1,by rw [l]; exact TerminalesHuella.uno (ramaD n)⟩
  exact trans us b1 (((exacto (by omega : 0<18*n+13)).mp u).1)

theorem intervalo (g : 0<x) (h : ¬Ciclica x) (p : Hasta x s d r) :
    Hojas H x t ↔ Terminal t ∧ Alcanza s t ∧ Alcanza t (ult (iterar H x)) := by
  constructor
  · intro w
    have y := extremo g w
    obtain ⟨i,_,u,v⟩ := w
    exact ⟨v,(principio g p v).mp ⟨i,u⟩,y⟩
  rintro ⟨u,v,w⟩
  have o := (principio g p u).mpr v
  have l := positivo g H
  have b : Hojas H x (ult (iterar H x)) := ⟨H,Nat.le_refl _,SelectorFinal.hoja l⟩
  rcases sinHueco g (prefijo g H) ((exacto g).mpr ⟨o,u⟩) b
      (positivoUlt l) (SelectorFinal.hoja l).2 w with q|⟨_,_,f,a,r⟩
  · exact q
  exact False.elim (h (ciclica a f r))

end EntreExtremos
#print axioms EntreExtremos.principio
#print axioms EntreExtremos.intervalo
