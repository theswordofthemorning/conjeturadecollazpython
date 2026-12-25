import CodexBAvocetasSepararUnCatalogoEnTresListas

/- Codex B · R2146 · Avocetas. Para cubrir una cola sin sobrepasar
n fórmulas, basta una identidad eventual o tres cubiertas de coste
total a lo sumo n. Los pasos de entrada son arbitrarios. -/
namespace CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres (Subregla)
open CodexBAvocetasSepararUnCatalogoEnTresListas

def alza (r : ℕ) (L : Lista) : Lista := L.map (fun p=>(r+3*p.1,3*p.2))

variable {x D U n a b c r : ℕ} {L : Lista}

theorem una (f : Alguna x D U) (h : 0<n) : Cubre x D U n := by
  obtain ⟨u,g⟩ := f
  refine ⟨[(u,1)],h,?_,u,fun t l=>⟨(u,1),by simp,t-u,by simp;omega⟩⟩
  intro p e
  have w := List.mem_singleton.mp e
  subst p
  exact ⟨by simp,by simpa [Subregla,Unica] using g⟩

theorem sube (g : Valida (sitio x D U r) D (U+1) L) : Valida x D U (alza r L) := by
  intro v e
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨a,b⟩ := g p h
  rw [desplaza,cambia] at b
  exact ⟨Nat.mul_pos (by decide) a,b⟩

theorem cubierto (e : Tapa L) (r : ℕ) :
    ∃N,∀t≥N,t%3=r → ∃p∈alza r L,∃i : ℕ,t=p.1+p.2*i := by
  obtain ⟨N,v⟩ := e
  refine ⟨3*N,fun t a b=>?_⟩
  obtain ⟨p,g,i,f⟩ := v (t/3) (by omega)
  refine ⟨_,List.mem_map.mpr ⟨p,g,rfl⟩,i,?_⟩
  change t=r+3*p.1+3*p.2*i
  rw [mul_assoc]
  omega

theorem junta (l : a+b+c≤n)
    (f : Cubre (sitio x D U 0) D (U+1) a)
    (g : Cubre (sitio x D U 1) D (U+1) b)
    (h : Cubre (sitio x D U 2) D (U+1) c) : Cubre x D U n := by
  obtain ⟨A,p,v,e⟩ := f
  obtain ⟨B,q,w,z⟩ := g
  obtain ⟨C,s,y,o⟩ := h
  refine ⟨alza 0 A ++ alza 1 B ++ alza 2 C,?_,?_,?_⟩
  · simp only [List.length_append,alza,List.length_map]
    omega
  · intro u m
    simp only [List.mem_append] at m
    rcases m with (a|b)|c
    · exact sube v _ a
    · exact sube w _ b
    exact sube y _ c
  obtain ⟨i,m⟩ := cubierto e 0
  obtain ⟨j,r⟩ := cubierto z 1
  obtain ⟨k,d⟩ := cubierto o 2
  refine ⟨i+j+k,fun t u=>?_⟩
  simp only [List.mem_append]
  have limite : t%3<3 := Nat.mod_lt _ (by decide)
  interval_cases b : t%3
  · obtain ⟨a,b,c⟩ := m t (by omega) b
    exact ⟨a,.inl (.inl b),c⟩
  · obtain ⟨a,b,c⟩ := r t (by omega) b
    exact ⟨a,.inl (.inr b),c⟩
  · obtain ⟨a,b,c⟩ := d t (by omega) b
    exact ⟨a,.inr b,c⟩

theorem exacta : Cubre x D U n ↔ 0<n ∧ (Alguna x D U ∨
    ∃a b c : ℕ,a+b+c≤n ∧ Cubre (sitio x D U 0) D (U+1) a ∧
      Cubre (sitio x D U 1) D (U+1) b ∧ Cubre (sitio x D U 2) D (U+1) c) := by
  constructor
  · intro g
    refine ⟨positivo g,?_⟩
    by_cases h : Alguna x D U
    · exact .inl h
    obtain ⟨L,u,p,t⟩ := g
    exact .inr ⟨_,_,_,(suma L).le.trans u,separa h p t (by decide),separa h p t (by decide),
      separa h p t (by decide)⟩
  rintro ⟨l,f|⟨a,b,c,r,v,w,q⟩⟩
  · exact una f l
  exact junta r v w q

end CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas
#print axioms CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas.una
#print axioms CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas.sube
#print axioms CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas.cubierto
#print axioms CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas.junta
#print axioms CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas.exacta
