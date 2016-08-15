FROM ocaml/opam:ubuntu-16.04_ocaml-4.02.3
RUN opam install -y menhir
RUN \
  curl https://s3-eu-west-1.amazonaws.com/rgrig-data-for-papers/javats-code.tar.bz2 \
  | tar xj \
  && cd javats-code \
  && ./build.sh
ENV PATH $HOME/javats-code/bin:$PATH
CMD /bin/bash
