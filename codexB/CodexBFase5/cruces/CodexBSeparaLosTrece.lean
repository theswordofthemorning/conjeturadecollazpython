import CodexBMarcasDelCruce

/- Codex B · Las trece secuencias del lado opuesto al 33279 son
   distintas entre sí bajo todo desplazamiento del índice. -/
namespace CodexBSeparaLosTrece
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCortesPorPadre CodexBCongruenciaDelCruce
open CodexBTablaDePatrones CodexBPatronPropio CodexBMarcasDelCruce
open CodexBPrevioDeV CodexBCuatroDescartes CodexBTextoDeUves CodexBRedDeOmar
open CodexBSubfamiliasDelCruce CodexBNudoCorto CodexBDosExcepciones
open CodexBNudoDeV (En dentro origen)
open CodexBRecuperaLaEntrada (entradas inversa)
open CodexBCincoPuertas (puerta)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes modelos faltan
variable {r s u t x y z a w b d : ℕ}

def Abierto (x : ℕ) := ¬previo x ∧ ¬Minima x

theorem pasa (p : Padre r) (q : Padre s) (h : Identicos r s d) :
    Abierto (P r t) ↔ Abierto (P s (t+d)) := by
  rw [Abierto,Abierto,entradas p q h,h]

theorem ecuacion (f : Nudo r s a z) (g : Nudo t 33279 w b)
    (c : Cita 33279 s 14 b z) : 4*iterar 16 w=coef r*a+suma r := by
  have h := CodexBDosLecturas.otra f c (by rw [puerta,ite_eq_left (CodexBCuatroDescartes.cero c)])
    (by have := c.1.2;omega)
  exact (CodexBFormaDelCruce.fuerza g f.1 h).2

theorem necesita (p : En r a) (h : opuesto r) (l : Abierto a) :
    (coef r*a+suma r)%6561∉faltan := by
  have i := (CodexBCortesPorPadre.datos p.1).2.2.2.1 h
  rcases CodexBCausasDeDescarte.exacto.mp l.2 with e|⟨_,_,_,_,_,_,g⟩|
    ⟨u,L,f,_,v,t,b,s,z,⟨_,q⟩,g,_⟩|⟨z,w,b,j,t,s,f,g,c,_⟩
  · exact (l.1 e).elim
  · have e := CodexBCorteEn3375.impar (x:=a) (by rwa [p.2])
    exact (CodexBExtremosDeRama.falta14 (by omega) g).elim
  · exfalso
    cases L with
    | nil =>
      rw [lee] at f
      subst u
      have e := p.2.symm.trans g.1.2
      have j := q.2.2.2.2.2
      rw [e] at i;omega
    | cons m L =>
      obtain ⟨y,c,k⟩ : ∃ y, enlace m a y ∧ lee L y u := f
      have j := ((CodexBPrefijoDeOnce.paso_inicial c k).mp v).1
      rw [p.2] at j;omega
  have e := p.2.symm.trans f.1.2
  subst j
  rw [←ecuacion f g c]
  exact fuera g.1

theorem testigo (p : Padre r) (h : opuesto r) :
    ∃ t, Abierto (P r t) ∧ P r t%243=CodexBMarcasDelCruce.marca r := by
  have j := CodexBPadresDelCruce.hasta p h
  let v := CodexBPadresDelCruce.previo r
  obtain ⟨u,z,l⟩ := CodexBSubfamiliasDelCruce.cero (nueve j.1 padres.2.1 rfl)
  have l0 := l
  obtain ⟨x,_,y,_,w,_,e⟩ : ∃ x, Nudo 327679 159 u x ∧ ∃ y, Nudo 159 159 x y ∧
      ∃ w, Nudo 159 v y w ∧ lee (final v 3375) w z := l0
  obtain ⟨a,g,n,_⟩ := CodexBOrdenDelCruce.completo j e rfl
  obtain ⟨b,i,c⟩ := separa e
  have ex := CodexBOrdenDelCruce.excluye ((simple (.dos _ _) _ _).mpr g) l
    (CodexBOrdenDelCruce.nueve j g l)
  refine ⟨a/589824,?_⟩
  rw [←origen g.1]
  exact ⟨⟨n,ex⟩,mide i.1 (ecuacion g i c)⟩

theorem permite (p : Padre r) (q : Padre s) (h : Identicos r s d)
    (a : opuesto r) (b : opuesto s) : posible r s := by
  obtain ⟨t,j,e⟩ := testigo p a
  exact prueba e (CodexBFijaLasClaves.clase p q h) (CodexBFijaLasClaves.doce p q h t)
    (necesita (dentro q _) b ((pasa p q h).mp j))

theorem distintos (p : r∈modelos) (q : s∈modelos) (h : Identicos r s d)
    (a : opuesto r) (b : opuesto s) : r=s := by
  have i := padre p
  have j := padre q
  obtain ⟨_,f⟩ := inversa j h
  exact distingue p q ⟨a,b,CodexBFijaLasClaves.clase i j h,permite i j h a b,permite j i f b a⟩

end CodexBSeparaLosTrece
#print axioms CodexBSeparaLosTrece.necesita
#print axioms CodexBSeparaLosTrece.testigo
#print axioms CodexBSeparaLosTrece.permite
#print axioms CodexBSeparaLosTrece.distintos
